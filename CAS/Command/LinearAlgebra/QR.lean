/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.LinearAlgebra.Cholesky

/-!
# QR factorizations: `#cas [qrDecomposition]`

QR factorizations of matrices with rational entries and at least as many rows as columns. SymPy's
`Matrix.QRdecomposition` and Mathematica's `QRDecomposition`, with `Qᵀ` in place of `Q`, compute
them too, and leave out the columns of `Q` and the rows of `R` that belong to dependent columns of
`A`. For an `A` with `m` rows and `n` columns, the statement is about Mathlib's
`Matrix (Fin m) (Fin n) ℝ`:

* `qrDecomposition`: `A = Q * R ∧ Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i`, with
  `Q` of the size of `A` and `R` square. Each entry of `Q` and `R` is a rational number times `√k`
  for a natural number `k`.

## Implementation notes

`QMatrix.qr` proposes the factors by the Gram-Schmidt process over `ℚ`, with the square roots of
the lengths only at the end, and they are not trusted. Column `k` of `Q` and row `k` of `R` have the
same square root, so the entries of `Q R` and `Qᵀ Q` are rational, and `surdTactic` proves the
equations entry by entry.

Mathlib's `InnerProductSpace.gramSchmidtOrthonormalBasis` gives the columns of a `Q` too, for
vectors of an abstract inner product space, but it does not evaluate. Here the entries of the
factors are written out.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., The Johns Hopkins
  University Press, Baltimore, 2013, <https://doi.org/10.56021/9781421407944>. Section 5.2, the QR
  factorization and the Gram-Schmidt process.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Algebra (proveStatement)

/-- The factorization `A = Q R` of an `A` with at least as many rows as columns, with orthonormal
columns in `Q` and `R` upper triangular with a diagonal `≥ 0`. The entries are pairs of `scaleSurd`.
The Gram-Schmidt process gives a vector for each column of `A`, its difference from its projection
on the columns before it. Where that is `0`, the column depends on those before it. Then `Q` gets
the first vector of the standard basis outside the span of the other vectors, made orthogonal to
them, and since it is orthogonal to every column of `A`, that row of `R` is `0`. -/
def QMatrix.qr (A : QMatrix) :
    Except String (Array (Array (ℚ × Nat)) × Array (Array (ℚ × Nat))) := do
  if A.rows < A.cols then throw "the matrix must have at least as many rows as columns"
  let dot (u v : Array ℚ) : ℚ := (u.zipWith (· * ·) v).sum
  -- A vector `0` of `U` changes nothing, since `x / 0 = 0`.
  let residual (U : QMatrix) (v : Array ℚ) : Array ℚ :=
    U.foldl (fun w u ↦ w.zipWith (· - dot u v / dot u u * ·) u) v
  let mut U : QMatrix := A.transpose.foldl (fun U a ↦ U.push (residual U a)) #[]
  for j in [0:A.cols] do
    if U[j]!.all (· = 0) then
      if let some u := (QMatrix.identity A.rows).findSome? fun e ↦
          Option.guard (·.any (· ≠ 0)) (residual U e) then
        U := U.set! j u
  let roots := U.map fun u ↦ RootSplit.sqrtParts (1 / dot u u)
  return (U.transpose.map (·.zipWith scaleSurd roots),
    (U.mul A).zipWith (fun row root ↦ row.map (scaleSurd · root)) roots)

/-- Run `#cas [qrDecomposition] A`. -/
def logQR (ref : Syntax) (input : Syntax) : CommandElabM Unit := do
  let name := "qrDecomposition"
  let A ← parseQMatrix input
  let (Q, R) ← match A.qr with
    | .ok factors => pure factors
    | .error reason => throwErrorAt input "{name}: {reason}"
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTermOver A (← `(ℝ))
    let Qt ← surdMatrixTerm Q
    let Rt ← surdMatrixTerm R
    proveStatement name
      (← `($At = $Qt * $Rt ∧ (Matrix.transpose $Qt) * $Qt = 1 ∧
        Matrix.IsUpperTriangular $Rt ∧ ∀ i, 0 ≤ $Rt i i))
      (← surdTactic)
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := s!"Q = {surdMatrixText Q}, R = {surdMatrixText R}"
    outputType := "QR factorization"
  } #[← evidence name "A = Q * R over ℝ with Qᵀ * Q = 1 and R upper triangular with a diagonal ≥ 0"
      proposition proof]
  -- Under `set_option cas.suggest true`: the theorem as an `example` proved by `cas`.
  offerExample proposition

end CAS.Command.LinearAlgebra

namespace CAS.Command

open Lean Elab Command

/-- `#cas [qrDecomposition] A` factors a matrix `A` with rational entries as `A = Q * R` over `ℝ`,
with orthonormal columns in `Q` and `R` upper triangular, and proves it.

## Theorem
The report proves `A = Q * R ∧ Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i` for
Mathlib's `Matrix (Fin m) (Fin n) ℝ`, where `Q` has the size of `A` and `R` is square.
`Q.transpose * Q = 1` says that the columns of `Q` are orthonormal, and `R.IsUpperTriangular` that
`R i j = 0` whenever `j < i`. Each entry of `Q` and `R` is a rational number times `Real.sqrt k`
for a natural number `k`, the same one in column `j` of `Q` and in row `j` of `R`, and the report
prints it exactly, such as `√2/2`.

## Conditions and limits
`A` is a matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]` with at least as many
rows as columns, and each entry is a closed rational expression such as `-3/2`, `0.25` or
`1/10^15`. Every such matrix has a factorization. When the columns of `A` are independent, the
diagonal of `R` is positive and there is only one. A column that depends on the ones before it
gives a row `0` in `R`, and that column of `Q` is a unit vector orthogonal to the columns of `A`.
The mode finds square factors of `k` by trial division up to `10^6`, so a `k` above `10^18` may
keep one.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, as for `luDecomposition`.

## Examples
```lean
#cas [qrDecomposition] !![1, 1; 1, 2]
```
```output
Output (QR factorization): Q = !![√2/2, -√2/2; √2/2, √2/2], R = !![√2, 3√2/2; 0, √2/2]
```
```lean
#cas [qrDecomposition] !![1, 0; 1, 1; 1, 2]
```
```output
Output (QR factorization): Q = !![√3/3, -√2/2; √3/3, 0; √3/3, √2/2], R = !![√3, √3; 0, √2]
```

## In a proof
```lean
theorem qr_two : ∃ Q R : Matrix (Fin 2) (Fin 2) ℝ, !![1, 1; 1, 2] = Q * R ∧
    Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas
```
`cas` finds the factors as the mode does, also for `∀ i, 0 < R i i` when the columns of `A` are
independent. It also checks factors written in the goal with entries as in the report, and proves
the goal false when a clause fails.

## See also
Mathematica `QRDecomposition`, which gives `Qᵀ` and `R`, SymPy `Matrix.QRdecomposition`. The modes
`choleskyDecomposition`, whose `L` for the matrix `Aᵀ * A` is `Rᵀ` when the columns of `A` are
independent, `leastSquares` and `luDecomposition`.

## Possible issues
```lean
#cas [qrDecomposition] !![1, 2, 3; 4, 5, 6]
```
```output
qrDecomposition: the matrix must have at least as many rows as columns
```
Three columns with two entries each cannot be orthonormal.
-/
syntax (name := casQRDecompositionCommand) "#cas" "[" &"qrDecomposition" "]" term : command

elab_rules : command
  | `(#cas [qrDecomposition] $A:term) => LinearAlgebra.logQR A A

end CAS.Command
