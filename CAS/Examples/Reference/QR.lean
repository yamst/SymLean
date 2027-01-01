/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# QR factorizations

The compiled examples of the docstring of `#cas [qrDecomposition]`. This file pins the report lines
that the docstring shows and proves its theorem, and checks the axioms of that proof. It also pins
the goals that `cas` refuses or proves false.
-/

@[expose] public section

namespace CAS.Examples.Reference.QR

set_option linter.hashCommand false

/--
Output (QR factorization): Q = !![√2/2, -√2/2; √2/2, √2/2], R = !![√2, 3√2/2; 0, √2/2]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [qrDecomposition] !![1, 1; 1, 2]

-- More rows than columns.
/--
Output (QR factorization): Q = !![√3/3, -√2/2; √3/3, 0; √3/3, √2/2], R = !![√3, √3; 0, √2]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [qrDecomposition] !![1, 0; 1, 1; 1, 2]

-- Rational lengths.
/--
Output (QR factorization): Q = !![6/7, -69/175, -58/175; 3/7, 158/175, 6/175; -2/7, 6/35, -33/35],
R = !![14, 21, -14; 0, 175, -70; 0, 0, 35]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [qrDecomposition] !![12, -51, 4; 6, 167, -68; -4, 24, -41]

-- A dependent column gives a zero row of `R` and a column of `Q` orthogonal to those of `A`.
/--
Output (QR factorization): Q = !![√5/5, 2√5/5; 2√5/5, -√5/5], R = !![√5, 2√5; 0, 0]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [qrDecomposition] !![1, 2; 2, 4]

-- The first column is zero, and the second is not.
/--
Output (QR factorization): Q = !![0, 1; 1, 0], R = !![0, 0; 0, 1]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [qrDecomposition] !![0, 1; 0, 0]

/--
info: Try this:
  [apply] example :
      !![1, 1; 1, 2] =
          !![1 / 2 * √2, -(1 / 2 * √2); 1 / 2 * √2, 1 / 2 * √2] *
            !![√2, 3 / 2 * √2; 0, 1 / 2 * √2] ∧
        !![1 / 2 * √2, -(1 / 2 * √2); 1 / 2 * √2, 1 / 2 * √2].transpose *
              !![1 / 2 * √2, -(1 / 2 * √2); 1 / 2 * √2, 1 / 2 * √2] =
            1 ∧
          !![√2, 3 / 2 * √2; 0, 1 / 2 * √2].IsUpperTriangular ∧
            ∀ (i : Fin 2), 0 ≤ !![√2, 3 / 2 * √2; 0, 1 / 2 * √2] i i := by
    cas
-/
#guard_msgs (whitespace := lax, substring := true) in
set_option cas.suggest true in
#cas [qrDecomposition] !![1, 1; 1, 2]

/-- The real matrix `!![1, 1; 1, 2]` is `Q * R` for a `Q` with orthonormal columns and an upper
triangular `R` with a nonnegative diagonal. -/
theorem qr_two : ∃ Q R : Matrix (Fin 2) (Fin 2) ℝ, !![1, 1; 1, 2] = Q * R ∧
    Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas

/--
info: 'CAS.Examples.Reference.QR.qr_two' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qr_two

/-- The same with the factors written out. -/
example : !![(1 : ℝ), 1; 1, 2] = !![√2/2, -√2/2; √2/2, √2/2] * !![√2, 3*√2/2; 0, √2/2] ∧
    Matrix.transpose !![√2/2, -√2/2; √2/2, √2/2] * !![√2/2, -√2/2; √2/2, √2/2] = 1 ∧
    Matrix.IsUpperTriangular !![√2, 3*√2/2; 0, √2/2] ∧
    ∀ i, 0 ≤ !![√2, 3*√2/2; 0, √2/2] i i := by
  cas

/-- Independent columns give a positive diagonal. -/
example : ∃ (Q : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    !![1, 0; 1, 1; 1, 2] = Q * R ∧ Q.transpose * Q = 1 ∧
    R.IsUpperTriangular ∧ ∀ i, 0 < R i i := by
  cas

/-- The variables and the clauses may come in any order, the condition on the diagonal may be
missing, the equations may be either way round, and the triangularity may be the
`Matrix.BlockTriangular` that it abbreviates. -/
example : ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
    1 = Q.transpose * Q ∧ R.BlockTriangular id ∧ Q * R = !![1, 1; 1, 2] := by
  cas

/-- The matrix may be a numeral, here zero with three rows and two columns. -/
example : ∃ (Q : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    0 = Q * R ∧ Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas

/--
error: qrDecomposition: the matrix must have at least as many rows as columns
-/
#guard_msgs (whitespace := lax) in
#cas [qrDecomposition] !![1, 2, 3; 4, 5, 6]

-- `cas` refuses for the same reason as the mode.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas QR factorization: the matrix must have at least as many rows as columns
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ (Q : Matrix (Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    !![1, 2] = Q * R ∧ Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas

-- `cas` finds both factors or checks both.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas QR factorization: quantify every factor, and the permutation if there is one, by `∃`, and
  nothing else, or write all of them out
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, !![3, 5; 4, 10] = !![3/5, -4/5; 4/5, 3/5] * R ∧
    Matrix.transpose !![(3/5 : ℝ), -4/5; 4/5, 3/5] * !![3/5, -4/5; 4/5, 3/5] = 1 ∧
    R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas

-- Without `Qᵀ * Q = 1` the statement is not that of the command.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas matrix factorization: expected `A = L * U`, `σ.permMatrix ℚ * A = L * U` or
  `A = L * diagonal d * Lᵀ` for matrices over `ℚ`, or `A = L * Lᵀ` or `A = Q * R` with
  `Qᵀ * Q = 1` over `ℝ`
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ Q R : Matrix (Fin 2) (Fin 2) ℝ, !![1, 1; 1, 2] = Q * R ∧
    R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i := by
  cas

-- Factors that make the statement false are refuted with a proof, here by the product.
/--
error: this goal is false: cas proved
  ¬!![1, 1; 1, 2] = !![√2 / 2, -√2 / 2; √2 / 2, √2 / 2] * !![√2, √2; 0, √2 / 2]
-/
#guard_msgs (error) in
example : !![(1 : ℝ), 1; 1, 2] = !![√2/2, -√2/2; √2/2, √2/2] * !![√2, √2; 0, √2/2] ∧
    Matrix.transpose !![√2/2, -√2/2; √2/2, √2/2] * !![√2/2, -√2/2; √2/2, √2/2] = 1 ∧
    Matrix.IsUpperTriangular !![√2, √2; 0, √2/2] := by
  cas

-- The columns of this `Q` are not orthonormal.
/--
error: this goal is false: cas proved
  ¬!![1, 1; 1, 2].transpose * !![1, 1; 1, 2] = 1
-/
#guard_msgs (error) in
example : !![(1 : ℝ), 1; 1, 2] = !![1, 1; 1, 2] * !![1, 0; 0, 1] ∧
    Matrix.transpose !![(1 : ℝ), 1; 1, 2] * !![1, 1; 1, 2] = 1 ∧
    Matrix.IsUpperTriangular !![(1 : ℝ), 0; 0, 1] := by
  cas

-- The columns of `Q` and the rows of `R` have the wrong sign.
/--
error: this goal is false: cas proved
  ¬∀ (i : Fin 2), 0 ≤ !![-√2, -3 * √2 / 2; 0, -√2 / 2] i i
-/
#guard_msgs (error) in
example : !![(1 : ℝ), 1; 1, 2] = !![-√2/2, √2/2; -√2/2, -√2/2] * !![-√2, -3*√2/2; 0, -√2/2] ∧
    Matrix.transpose !![-√2/2, √2/2; -√2/2, -√2/2] * !![-√2/2, √2/2; -√2/2, -√2/2] = 1 ∧
    Matrix.IsUpperTriangular !![-√2, -3*√2/2; 0, -√2/2] ∧
    ∀ i, 0 ≤ !![-√2, -3*√2/2; 0, -√2/2] i i := by
  cas

end CAS.Examples.Reference.QR
