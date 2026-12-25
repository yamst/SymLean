/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Headline
public import CAS.Command.LinearAlgebra.RowReduce
public meta import Lean.Meta.Tactic.TryThis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Matrix decompositions: `#cas [luDecomposition]`, `[pluDecomposition]`

For square matrices with rational entries, as Mathematica's `LUDecomposition` and SymPy's
`Matrix.LUdecomposition`. The statements are about Mathlib's `Matrix (Fin n) (Fin n) ℚ`, with
`L` unit lower triangular and `U` upper triangular in the sense of Mathlib's
`Matrix.BlockTriangular`, as in `Matrix.det_of_lowerTriangular` and `Matrix.det_of_upperTriangular`:

* `luDecomposition`: `A = L * U ∧ L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧
  U.BlockTriangular id`, without row exchanges;
* `pluDecomposition`: `σ.permMatrix ℚ * A = L * U ∧ …` with the same three conditions, for a
  permutation `σ : Equiv.Perm (Fin n)` written as a product of `Equiv.swap`s. Row `i` of
  `σ.permMatrix ℚ * A` is row `σ i` of `A` (`Matrix.permMatrix_mulVec`). Every square matrix has
  such a factorization.

## Implementation notes

The factors are a certificate: `QMatrix.lu?` of `CAS/Command/LinearAlgebra/Basic.lean` proposes
them by Gaussian elimination (Doolittle's form, Golub and Van Loan, Section 3.2), and the kernel
checks the product and the three triangularity conditions by evaluation (`decide +kernel`).
Nothing about the elimination is trusted.

With pivoting, the pivot of column `k` is the entry of largest absolute value on or below the
diagonal, the first such row on a tie (partial pivoting, Golub and Van Loan, Section 3.4), so
the entries of `L` lie in `[-1, 1]`. The elimination swaps rows whenever that entry is not on
the diagonal, not only when the diagonal entry is `0`.

A zero pivot whose column below it is zero is kept: that column of `L` is the unit vector, and
the elimination goes on. Without pivoting, a zero pivot with a nonzero entry below it stops the
elimination, and `luDecomposition` refuses with the column and the row (`luRefusal`). It does
not claim that `A` has no LU factorization: for a singular `A`, an earlier zero pivot leaves a
column of `L` free, and another choice can continue. `!![0, 1, 0; 0, 0, 0; 0, 1, 1]` is refused,
and yet it is `L * U` for `L = !![1, 0, 0; -1, 1, 0; 0, 1, 1]` and
`U = !![0, 1, 0; 0, 1, 0; 0, 0, 1]`, which `cas` checks when they are stated.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., The Johns Hopkins
  University Press, Baltimore, 2013, <https://doi.org/10.56021/9781421407944>. Section 3.2, the
  LU factorization by Gaussian elimination, and Section 3.4, partial pivoting.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Algebra (natTerm proveStatement)

/-- What stopped the elimination of `QMatrix.lu?` without row exchanges, from its error `(k, i)`.
It names the column and the row and claims nothing more: after an earlier zero pivot, `A` can have
an LU factorization that this elimination does not find (`#cas [luDecomposition]` refuses
`!![0, 1, 0; 0, 0, 0; 0, 1, 1]`, which has one). -/
def luRefusal (k i : Nat) : String :=
  s!"elimination without row exchanges meets the pivot 0 in column {k} above a nonzero entry \
    in row {i}"

/-- The permutation `σ : Equiv.Perm (Fin n)` with `σ.permMatrix ℚ * A = P A` for the row
exchanges `swaps` of `QMatrix.lu?`: `Equiv.swap k₀ p₀ * Equiv.swap k₁ p₁ * …`, and `1` without
exchanges. Row `i` of `σ.permMatrix ℚ * A` is row `σ i` of `A`, so exchanging rows `k` and `p`
of it gives `(σ * Equiv.swap k p).permMatrix ℚ * A`. -/
def permTerm (swaps : Array (Nat × Nat)) (n : Nat) : TermElabM (TSyntax `term) := do
  let some (k, p) := swaps[0]? | `((1 : Equiv.Perm (Fin $(natTerm n))))
  let mut σ ← `(Equiv.swap $(← finTerm k n) $(← finTerm p n))
  for (k, p) in swaps.extract 1 swaps.size do
    σ ← `($σ * Equiv.swap $(← finTerm k n) $(← finTerm p n))
  `(($σ : Equiv.Perm (Fin $(natTerm n))))

/-- The permutation as text `swap k₀ p₀ * swap k₁ p₁ * …`, or `1`. -/
def permText (swaps : Array (Nat × Nat)) : String :=
  if swaps.isEmpty then "1"
  else " * ".intercalate (swaps.toList.map fun (k, p) ↦ s!"swap {k} {p}")

/-- The tactic proving `left = L * U ∧ L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧
U.BlockTriangular id` for matrix literals, its clauses in any order and its equation either way
round, each clause by kernel evaluation; `#cas [luDecomposition]`, `#cas [pluDecomposition]` and
the route of `cas` for these goals (`CAS.Command.AlgebraGoals.closeLU`) prove them with it. In
the triangularity clauses, `OrderDual.toDual_lt_toDual` and `id_eq` turn the comparisons into
`i < j` and `j < i` of `Fin n`, and, as in `reducedRowEchelonProof`, `Matrix.of_apply` turns the
entries of a literal into entries of a function: the `Decidable` instance of the clause is found
only then. -/
def luTactic : TermElabM (TSyntax `tactic) :=
  `(tactic| (
    repeat' apply And.intro
    all_goals first
      | decide +kernel
      | (unfold Matrix.BlockTriangular
         simp only [OrderDual.toDual_lt_toDual, id_eq, Matrix.of_apply]
         decide +kernel)))

/-- Run `#cas [luDecomposition] A`, or with `pivoting`, `#cas [pluDecomposition] A`. -/
def logLU (ref : Syntax) (pivoting : Bool) (input : Syntax) : CommandElabM Unit := do
  let name := if pivoting then "pluDecomposition" else "luDecomposition"
  let A ← parseQMatrix input
  unless A.rows = A.cols do throwErrorAt input "{name}: the matrix must be square"
  let n := A.rows
  let (swaps, L, U) ← match A.lu? pivoting with
    | .ok factors => pure factors
    | .error (k, i) =>
        -- Only without pivoting: the same matrix factors once rows are exchanged.
        let plu := s!"#cas [pluDecomposition] {A.text}"
        let command ← getRef
        liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion command
          { suggestion := .string plu } (origSpan? := command)
        throwErrorAt input "{name}: {luRefusal k i}; use {plu}"
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTerm A n n
    let Lt ← matrixTerm L n n
    let Ut ← matrixTerm U n n
    let σ ← permTerm swaps n
    let left ← if pivoting then `((Equiv.Perm.permMatrix ℚ $σ) * $At) else pure At
    proveStatement name
      (← `($left = $Lt * $Ut ∧ Matrix.BlockTriangular $Lt OrderDual.toDual ∧
        (∀ i, $Lt i i = 1) ∧ Matrix.BlockTriangular $Ut id))
      (← luTactic)
  let factors := s!"L = {L.text}, U = {U.text}"
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := if pivoting then
        s!"σ = {permText swaps}, rows of A in the order {(QMatrix.rowOrder n swaps).toList}, \
          {factors}"
      else factors
    outputType := if pivoting then "PLU factorization" else "LU factorization"
  } #[← evidence name
      (if pivoting then
        "σ.permMatrix ℚ * A = L * U with L unit lower triangular and U upper triangular"
      else "A = L * U with L unit lower triangular and U upper triangular")
      proposition proof]
  -- Under `set_option cas.suggest true`: the theorem as an `example` proved by `cas`.
  offerExample proposition

end CAS.Command.LinearAlgebra

namespace CAS.Command

open Lean Elab Command

/-- `#cas [luDecomposition] A` factors a square matrix `A` with rational entries as `A = L * U`,
with `L` unit lower triangular and `U` upper triangular, and proves it.

## Theorem
The report proves `A = L * U ∧ L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧
U.BlockTriangular id` for Mathlib's `Matrix (Fin n) (Fin n) ℚ`. `M.BlockTriangular id` says that
`M i j = 0` whenever `j < i`, and `M.BlockTriangular OrderDual.toDual` that `M i j = 0` whenever
`i < j`. The kernel checks every clause by evaluation.

## Conditions and limits
`A` is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. The elimination makes
no row exchanges, so it refuses a matrix on which it meets a zero pivot above a nonzero entry,
names the column and the row, and offers `#cas [pluDecomposition]` with the same matrix in place
of the command. A refusal does not say that `A` has no LU factorization: after an earlier zero
pivot, another choice of `L` can continue where this elimination stops.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, when that example elaborates there without errors to a
declaration of the theorem with no `sorry` (`cas.suggest`).

## Examples
```lean
#cas [luDecomposition] !![2, 1; 4, 5]
```
```output
Output (LU factorization): L = !![1, 0; 2, 1], U = !![2, 1; 0, 3]
```
```lean
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```
```output
Output (LU factorization): L = !![1, 0, 0; 4, 1, 0; 7, 2, 1], U = !![1, 2, 3; 0, -3, -6; 0, 0, 1]
```

## In a proof
```lean
theorem lu_two : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ, !![2, 1; 4, 5] = L * U ∧
    L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id := by
  cas
```
`cas` finds the factors as the mode does. It also checks factors written in the goal: it refuses
a product that is not `A` with the product it computed, and a factor that is not triangular.

## See also
Mathematica `LUDecomposition`, SymPy `Matrix.LUdecomposition`. The modes `pluDecomposition`,
`rowReduce`, `det` and `positiveDefinite`, whose certificate is the factorization `A = L D Lᵀ` of
a symmetric matrix.

## Possible issues
```lean
#cas [luDecomposition] !![0, 1; 1, 0]
```
```output
luDecomposition: elimination without row exchanges meets the pivot 0 in column 0 above a nonzero
entry in row 1; use #cas [pluDecomposition] !![0, 1; 1, 0]
```
This matrix has no LU factorization: `L * U` has the entry `u₀₀` in its corner, and the entry
below it is `l₁₀ u₀₀`. `#cas [pluDecomposition]` factors it after a row exchange.
-/
syntax (name := casLUDecompositionCommand) "#cas" "[" &"luDecomposition" "]" term : command

/-- `#cas [pluDecomposition] A` factors a square matrix `A` with rational entries as
`P * A = L * U`, with `P` a permutation matrix, `L` unit lower triangular and `U` upper
triangular, and proves it.

## Theorem
The report proves `σ.permMatrix ℚ * A = L * U ∧ L.BlockTriangular OrderDual.toDual ∧
(∀ i, L i i = 1) ∧ U.BlockTriangular id` for Mathlib's `Matrix (Fin n) (Fin n) ℚ` and a
permutation `σ : Equiv.Perm (Fin n)` written as a product of `Equiv.swap`s. Row `i` of
`σ.permMatrix ℚ * A` is row `σ i` of `A`, and the report prints these rows in order. The kernel
checks every clause by evaluation.

## Conditions and limits
`A` is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. Every square matrix has
such a factorization, singular ones included. The pivot of each column is the entry of largest
absolute value on or below the diagonal (partial pivoting), the first one on a tie, so every
entry of `L` lies in `[-1, 1]`.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, as for `luDecomposition`.

## Examples
```lean
#cas [pluDecomposition] !![0, 1; 1, 0]
```
```output
Output (PLU factorization): σ = swap 0 1, rows of A in the order [1, 0], L = !![1, 0; 0, 1],
U = !![1, 0; 0, 1]
```
```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```
```output
Output (PLU factorization): σ = swap 0 2 * swap 1 2, rows of A in the order [2, 0, 1],
L = !![1, 0, 0; 1/7, 1, 0; 4/7, 1/2, 1], U = !![7, 8, 10; 0, 6/7, 11/7; 0, 0, -1/2]
```

## In a proof
```lean
theorem plu_swap : ∃ (σ : Equiv.Perm (Fin 2)) (L U : Matrix (Fin 2) (Fin 2) ℚ),
    σ.permMatrix ℚ * !![0, 1; 1, 0] = L * U ∧
    L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id := by
  cas
```
`cas` finds the permutation and the factors as the mode does.

## See also
Mathematica `LUDecomposition`, SymPy `Matrix.LUdecomposition`, SciPy `scipy.linalg.lu`. The modes
`luDecomposition`, `rowReduce` and `det`.

## Possible issues
```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6]
```
```output
pluDecomposition: the matrix must be square
```
The factorization is for square matrices only.
-/
syntax (name := casPLUDecompositionCommand) "#cas" "[" &"pluDecomposition" "]" term : command

elab_rules : command
  | `(#cas [luDecomposition] $A:term) => LinearAlgebra.logLU A false A
  | `(#cas [pluDecomposition] $A:term) => LinearAlgebra.logLU A true A

end CAS.Command
