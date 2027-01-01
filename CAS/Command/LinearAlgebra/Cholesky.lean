/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.LinearAlgebra.Decomposition
public import CAS.Command.LinearAlgebra.Eigen

/-!
# Symmetric factorizations: `#cas [ldlDecomposition]`, `[choleskyDecomposition]`

Factorizations of symmetric matrices with rational entries, which SymPy's
`Matrix.LDLdecomposition` and `Matrix.cholesky` compute too, and Mathematica's
`CholeskyDecomposition` with the upper triangular `Lᵀ` as its answer. The statements are about
Mathlib's `Matrix (Fin n) (Fin n) K`:

* `ldlDecomposition`: `A = L * Matrix.diagonal d * L.transpose ∧ L.IsLowerTriangular ∧
  ∀ i, L i i = 1` over `ℚ`, without row exchanges;
* `choleskyDecomposition`: `A = L * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, 0 < L i i` over `ℝ`,
  for a positive definite `A`. Each entry of `L` is a rational number times `√m` for a natural
  number `m`.

## Implementation notes

`QMatrix.ldlFactors` and `QMatrix.cholesky` propose the factors, and they are not trusted. The
kernel checks `A = L D Lᵀ` and the conditions on `L` by evaluation. It cannot evaluate a real
square root, so `surdTactic` proves `A = L Lᵀ` entry by entry: every entry of `L Lᵀ` is a sum
of products of two entries of the same column, and those are rational because they have the same
`√m`.

Mathlib's `LDL.lower` and `LDL.diag` are factors of a positive definite matrix too, but they come
from the Gram-Schmidt process and do not evaluate. Here the entries of the factors are written out,
and `A = L D Lᵀ` is stated for every symmetric `A` that has such a factorization.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., The Johns Hopkins
  University Press, Baltimore, 2013, <https://doi.org/10.56021/9781421407944>. Section 4.1, the
  `L D Lᵀ` factorization, and Section 4.2, the Cholesky factorization.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Algebra (natTerm proveStatement)

/-- Fail unless the square matrix `A` is symmetric. -/
def QMatrix.requireSymmetric (A : QMatrix) : Except String Unit := do
  if let some (i, j) := A.asymmetricEntry? then
    throw s!"the matrix is not symmetric, the entries ({i}, {j}) and ({j}, {i}) differ; \
      use {A.alternative}"

/-- The factorization `A = L D Lᵀ` of a square `A`, with `L` unit lower triangular and `D` the
diagonal matrix of the returned vector, whenever there is one. It is the factorization `A = L U` of
`QMatrix.lu`: for a symmetric `A` the matrix `L⁻¹ A L⁻ᵀ = U L⁻ᵀ` is symmetric and upper triangular,
so it is a diagonal matrix `D`, and `U = D Lᵀ`. -/
def QMatrix.ldlFactors (A : QMatrix) : Except String (QMatrix × Array ℚ) := do
  A.requireSymmetric
  let (L, U) ← A.lu
  return (L, U.mapIdx fun i row ↦ row[i]!)

/-- The number `a c √m` as the pair `(a c, m)`, for the pair `(c, m)` of `RootSplit.sqrtParts`, and
`0` as `(0, 1)`. -/
def scaleSurd (a : ℚ) : ℚ × Nat → ℚ × Nat
  | (c, m) => if a = 0 then (0, 1) else (a * c, m)

/-- The Cholesky factor of a positive definite `A`, with its entries as pairs of `scaleSurd`. It is
`L₀ diag(√d₀, √d₁, …)` for the factorization `A = L₀ D L₀ᵀ` of `QMatrix.ldl`, so the nonzero entries
of a column have the same `m`. For another square matrix the error says why it is not positive
definite. -/
def QMatrix.cholesky (A : QMatrix) : Except String (Array (Array (ℚ × Nat))) := do
  A.requireSymmetric
  match A.ldl true with
  | .error x => throw s!"the matrix is not positive definite, xᵀAx ≤ 0 for x = {x.toList}; \
      use {A.alternative}"
  | .ok (L₀, D) =>
    return L₀.map (·.zipWith scaleSurd (D.map RootSplit.sqrtParts))

/-- The matrix with the entries `c √m`, given as pairs `(c, m)`, as a term of
`Matrix (Fin m) (Fin n) ℝ`. -/
def surdMatrixTerm (M : Array (Array (ℚ × Nat))) : TermElabM (TSyntax `term) := do
  let rows ← M.mapM fun row ↦ do
    let entries ← row.mapM fun (c, m) ↦ surdTerm 0 c m
    `(![$entries,*])
  `((Matrix.of ![$rows,*] :
    Matrix (Fin $(natTerm M.size)) (Fin $(natTerm (M.getD 0 #[]).size)) ℝ))

/-- The matrix with the entries `c √m`, given as pairs `(c, m)`, as text `!![a, b; c, d]`. -/
def surdMatrixText (M : Array (Array (ℚ × Nat))) : String :=
  let entry := fun (c, m) ↦ offsetText 0 (c ≥ 0) (surdText c m)
  "!![" ++ "; ".intercalate (M.toList.map fun row ↦ ", ".intercalate (row.toList.map entry)) ++ "]"

/-- The tactic proving a factorization over `ℝ` whose factors have square roots, such as
`A = L * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, 0 < L i i`, with the clauses in any order and the
equations either way round. The matrices are literals or numerals, and the entries of the factors
are rational multiples of square roots such that equal roots meet in every product: the same root
down each column of `L`, or for `A = Q * R` down column `k` of `Q` and along row `k` of `R`. The
proof becomes an auxiliary lemma: outside a module, checking its steps again would compare different
real entries by unfolding `Real.mul`. The outer `first` is there because `as_aux_lemma` recovers
from errors, and would admit a clause that `all_goals` does not prove. -/
def surdTactic : TermElabM (TSyntax `tactic) :=
  `(tactic| as_aux_lemma => first
    | (repeat' apply And.intro
       all_goals first
        | (intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
        | (intro i; fin_cases i <;> (try norm_num) <;> (try positivity); done)
        | (ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply,
              Fin.sum_univ_succ] <;>
            ring_nf <;> norm_num
           done))
    | fail "the proof entry by entry failed: a clause is false for these factors, or their entries \
        are not rational multiples of square roots that cancel in the products")

/-- The tactic proving the negation of one clause of the statement of `surdTactic` that is false. -/
def surdRefutation : TermElabM (TSyntax `tactic) :=
  `(tactic| (
    intro h
    first
      | (rw [← Matrix.ext_iff] at h
         norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply,
           Fin.sum_univ_succ] at h <;> ring_nf at h <;> norm_num at h <;> done)
      | (norm_num [Matrix.IsLowerTriangular, Matrix.IsUpperTriangular, Matrix.BlockTriangular,
          Fin.forall_fin_succ] at h <;> done)
      -- What is left of `h` is `x < 0` or `x ≤ 0` for an `x > 0`, or a conjunction of such.
      | (norm_num [neg_div, Fin.forall_fin_succ] at h <;> (try replace h := And.left h) <;> first
          | exact absurd h (not_lt.mpr (by positivity))
          | exact absurd h (not_le.mpr (by positivity)))))

/-- Run `#cas [ldlDecomposition] A`. -/
def logLDL (ref : Syntax) (input : Syntax) : CommandElabM Unit := do
  let name := "ldlDecomposition"
  let (A, L, d) ← factorSquare name QMatrix.ldlFactors input
  let n := A.rows
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTerm A n n
    let Lt ← matrixTerm L n n
    let dt ← vectorTerm d
    proveStatement name
      (← `($At = $Lt * (Matrix.diagonal $dt) * Matrix.transpose $Lt ∧
        Matrix.IsLowerTriangular $Lt ∧ ∀ i, $Lt i i = 1))
      (← kernelDecide)
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := s!"L = {L.text}, d = {vectorText d}"
    outputType := "LDLᵀ factorization"
  } #[← evidence name "A = L * diagonal d * Lᵀ with L unit lower triangular" proposition proof]
  -- Under `set_option cas.suggest true`: the theorem as an `example` proved by `cas`.
  offerExample proposition

/-- Run `#cas [choleskyDecomposition] A`. -/
def logCholesky (ref : Syntax) (input : Syntax) : CommandElabM Unit := do
  let name := "choleskyDecomposition"
  let (A, L) ← factorSquare name QMatrix.cholesky input
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTermOver A (← `(ℝ))
    let Lt ← surdMatrixTerm L
    proveStatement name
      (← `($At = $Lt * Matrix.transpose $Lt ∧
        Matrix.IsLowerTriangular $Lt ∧ ∀ i, 0 < $Lt i i))
      (← surdTactic)
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := s!"L = {surdMatrixText L}"
    outputType := "Cholesky factorization"
  } #[← evidence name "A = L * Lᵀ over ℝ with L lower triangular and a positive diagonal"
      proposition proof]
  -- Under `set_option cas.suggest true`: the theorem as an `example` proved by `cas`.
  offerExample proposition

end CAS.Command.LinearAlgebra

namespace CAS.Command

open Lean Elab Command

/-- `#cas [ldlDecomposition] A` factors a symmetric matrix `A` with rational entries as
`A = L * diagonal d * Lᵀ`, with `L` unit lower triangular, and proves it.

## Theorem
The report proves `A = L * Matrix.diagonal d * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, L i i = 1`
for Mathlib's `Matrix (Fin n) (Fin n) ℚ` and a vector `d : Fin n → ℚ`. `L.IsLowerTriangular` says
that `L i j = 0` whenever `i < j`. The kernel checks every clause by evaluation.

## Conditions and limits
`A` is a symmetric matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. `A` need not be positive
definite, and the entries of `d` may be negative or `0`. The mode makes no row exchanges. It finds
a factorization whenever there is one. Otherwise it refuses, names the entries or the row that
stopped it, numbered from `0`, and offers `#cas [pluDecomposition]` with the same matrix in place of
the command. A refusal is not a proof that `A` has no such factorization.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, as for `luDecomposition`.

## Examples
```lean
#cas [ldlDecomposition] !![4, 2; 2, 3]
```
```output
Output (LDLᵀ factorization): L = !![1, 0; 1/2, 1], d = ![4, 2]
```
```lean
#cas [ldlDecomposition] !![1, 2; 2, 1]
```
```output
Output (LDLᵀ factorization): L = !![1, 0; 2, 1], d = ![1, -3]
```

## In a proof
```lean
theorem ldl_two : ∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    !![4, 2; 2, 3] = L * Matrix.diagonal d * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas
```
`cas` finds `L` and `d` as the mode does. It checks factors written in the goal as for
`luDecomposition`.

## See also
SymPy `Matrix.LDLdecomposition`. The modes `choleskyDecomposition`, `luDecomposition` and
`positiveDefinite`, which is `True` exactly when every entry of `d` is positive.

## Possible issues
```lean
#cas [ldlDecomposition] !![1, 2; 3, 4]
```
```output
ldlDecomposition: the matrix is not symmetric, the entries (0, 1) and (1, 0) differ;
use #cas [pluDecomposition] !![1, 2; 3, 4]
```
The product `L * diagonal d * Lᵀ` is symmetric, so `A` has to be.
-/
syntax (name := casLDLDecompositionCommand) "#cas" "[" &"ldlDecomposition" "]" term : command

/-- `#cas [choleskyDecomposition] A` factors a positive definite matrix `A` with rational entries as
`A = L * Lᵀ` over `ℝ`, with `L` lower triangular and a positive diagonal, and proves it.

## Theorem
The report proves `A = L * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, 0 < L i i` for Mathlib's
`Matrix (Fin n) (Fin n) ℝ`. `L.IsLowerTriangular` says that `L i j = 0` whenever `i < j`. Each entry
of `L` is a rational number times `Real.sqrt m` for a natural number `m`, the same `m` down each
column, and the report prints it exactly, such as `√2` or `-3√5/2`.

## Conditions and limits
`A` is a symmetric matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. `A` must be positive
definite. Otherwise the mode refuses, with the entries that differ or a vector `x ≠ 0` with
`xᵀ A x ≤ 0`, and offers the command of another factorization of the same matrix in place of this
one: `#cas [ldlDecomposition]` when there is one, and `#cas [pluDecomposition]` otherwise. The
mode finds square factors of `m` by trial division up to `10^6`, so an `m` above `10^18` may keep
one.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, as for `luDecomposition`.

## Examples
```lean
#cas [choleskyDecomposition] !![4, 2; 2, 3]
```
```output
Output (Cholesky factorization): L = !![2, 0; 1, √2]
```
```lean
#cas [choleskyDecomposition] !![2, 1, 0; 1, 2, 1; 0, 1, 2]
```
```output
Output (Cholesky factorization): L = !![√2, 0, 0; √2/2, √6/2, 0; 0, √6/3, 2√3/3]
```

## In a proof
```lean
theorem cholesky_two : ∃ L : Matrix (Fin 2) (Fin 2) ℝ, !![4, 2; 2, 3] = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas
```
`cas` finds `L` as the mode does. It also checks an `L` written in the goal with entries as in the
report, and proves the goal false when a clause fails.

## See also
Mathematica `CholeskyDecomposition`, which gives `Lᵀ`, SymPy `Matrix.cholesky`. The modes
`ldlDecomposition`, which has no square roots, `qrDecomposition`, and `positiveDefinite`, which
proves that a matrix is or is not positive definite.

## Possible issues
```lean
#cas [choleskyDecomposition] !![1, 2; 2, 1]
```
```output
choleskyDecomposition: the matrix is not positive definite, xᵀAx ≤ 0 for x = [-2, 1];
use #cas [ldlDecomposition] !![1, 2; 2, 1]
```
Only a positive definite matrix has a Cholesky factorization. Here `xᵀ A x = -3`.
-/
syntax (name := casCholeskyDecompositionCommand)
  "#cas" "[" &"choleskyDecomposition" "]" term : command

elab_rules : command
  | `(#cas [ldlDecomposition] $A:term) => LinearAlgebra.logLDL A A
  | `(#cas [choleskyDecomposition] $A:term) => LinearAlgebra.logCholesky A A

end CAS.Command
