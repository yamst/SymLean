/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Symmetric factorizations

The compiled examples of the docstrings of `#cas [ldlDecomposition]` and
`#cas [choleskyDecomposition]`. Each section pins the report lines that a docstring shows and proves
its theorem, and checks the axioms of that proof. It also pins the goals that `cas` refuses or
proves false.
-/

@[expose] public section

namespace CAS.Examples.Reference.Cholesky

set_option linter.hashCommand false

/-! ## ldlDecomposition -/

/--
Output (LDLᵀ factorization): L = !![1, 0; 1/2, 1], d = ![4, 2]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ldlDecomposition] !![4, 2; 2, 3]

/--
Output (LDLᵀ factorization): L = !![1, 0; 2, 1], d = ![1, -3]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ldlDecomposition] !![1, 2; 2, 1]

-- A singular matrix, with a pivot `0`.
/--
Output (LDLᵀ factorization): L = !![1, 0, 0; 2, 1, 0; 3, 0, 1], d = ![1, 0, -4]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ldlDecomposition] !![1, 2, 3; 2, 4, 6; 3, 6, 5]

/--
info: Try this:
  [apply] example :
      !![(4 : ℚ), (2 : ℚ); (2 : ℚ), (3 : ℚ)] =
          !![(1 : ℚ), (0 : ℚ); (1 / 2 : ℚ), (1 : ℚ)] * Matrix.diagonal ![(4 : ℚ), (2 : ℚ)] *
            !![(1 : ℚ), (0 : ℚ); (1 / 2 : ℚ), (1 : ℚ)].transpose ∧
        !![(1 : ℚ), (0 : ℚ); (1 / 2 : ℚ), (1 : ℚ)].IsLowerTriangular ∧
          ∀ (i : Fin (2 : ℕ)), !![(1 : ℚ), (0 : ℚ); (1 / 2 : ℚ), (1 : ℚ)] i i = (1 : ℚ) := by
    cas
-/
#guard_msgs (whitespace := lax, substring := true) in
set_option cas.suggest true in
#cas [ldlDecomposition] !![4, 2; 2, 3]

/-- The symmetric rational matrix `!![4, 2; 2, 3]` is `L * diagonal d * Lᵀ` for a unit lower
triangular `L` and a vector `d`. -/
theorem ldl_two : ∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    !![4, 2; 2, 3] = L * Matrix.diagonal d * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas

/--
info: 'CAS.Examples.Reference.Cholesky.ldl_two' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldl_two

/-- The same with the factors written out. -/
example : !![(4 : ℚ), 2; 2, 3] =
      !![1, 0; 1/2, 1] * Matrix.diagonal ![4, 2] * Matrix.transpose !![1, 0; 1/2, 1] ∧
    Matrix.IsLowerTriangular !![(1 : ℚ), 0; 1/2, 1] ∧ ∀ i, !![(1 : ℚ), 0; 1/2, 1] i i = 1 := by
  cas

/-- The variables and the clauses may come in any order, a condition may be missing, the equation
may be either way round, and the triangularity may be the `Matrix.BlockTriangular` that it
abbreviates. -/
example : ∃ (d : Fin 2 → ℚ) (L : Matrix (Fin 2) (Fin 2) ℚ), L.BlockTriangular OrderDual.toDual ∧
    L * Matrix.diagonal d * L.transpose = !![4, 2; 2, 3] := by
  cas

/-- The matrix may be a numeral, here the identity. -/
example : ∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    1 = L * Matrix.diagonal d * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas

/--
info: Try this:
  [apply] #cas [pluDecomposition] !![1, 2; 3, 4]
---
error: ldlDecomposition: the matrix is not symmetric, the entries (0, 1) and (1, 0) differ;
use #cas [pluDecomposition] !![1, 2; 3, 4]
-/
#guard_msgs (whitespace := lax) in
#cas [ldlDecomposition] !![1, 2; 3, 4]

/--
info: Try this:
  [apply] #cas [pluDecomposition] !![0, 1; 1, 0]
---
error: ldlDecomposition: found no multiples of the rows above that clear the entries left of the
diagonal in row 1; use #cas [pluDecomposition] !![0, 1; 1, 0]
-/
#guard_msgs (whitespace := lax) in
#cas [ldlDecomposition] !![0, 1; 1, 0]

/--
ldlDecomposition: the matrix must be square
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ldlDecomposition] !![1, 2, 3; 4, 5, 6]

-- `cas` refuses for the same reason as the mode.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas LDLᵀ factorization: the matrix is not symmetric, the entries (0, 1) and (1, 0) differ;
  use #cas [pluDecomposition] !![1, 2; 3, 4]
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    !![1, 2; 3, 4] = L * Matrix.diagonal d * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas

-- `cas` finds both factors or checks both.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas LDLᵀ factorization: quantify every factor, and the permutation if there is one, by `∃`, and
  nothing else, or write all of them out
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ L : Matrix (Fin 2) (Fin 2) ℚ,
    !![4, 2; 2, 3] = L * Matrix.diagonal ![4, 2] * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas

-- Factors that make the statement false are refuted with a proof.
/--
error: this goal is false: cas proved
  !![1, 0; 1 / 2, 1] * Matrix.diagonal ![4, 3] * !![1, 0; 1 / 2, 1].transpose = !![4, 2; 2, 4]
-/
#guard_msgs (error) in
example : !![(4 : ℚ), 2; 2, 3] =
      !![1, 0; 1/2, 1] * Matrix.diagonal ![4, 3] * Matrix.transpose !![1, 0; 1/2, 1] ∧
    Matrix.IsLowerTriangular !![(1 : ℚ), 0; 1/2, 1] ∧ ∀ i, !![(1 : ℚ), 0; 1/2, 1] i i = 1 := by
  cas

/--
error: this goal is false: cas proved
  ¬∀ (i : Fin 2), !![2, 0; 1, 1] i i = 1
-/
#guard_msgs (error) in
example : !![(4 : ℚ), 2; 2, 2] =
      !![2, 0; 1, 1] * Matrix.diagonal ![1, 1] * Matrix.transpose !![2, 0; 1, 1] ∧
    Matrix.IsLowerTriangular !![(2 : ℚ), 0; 1, 1] ∧ ∀ i, !![(2 : ℚ), 0; 1, 1] i i = 1 := by
  cas

/-! ## choleskyDecomposition -/

/--
Output (Cholesky factorization): L = !![2, 0; 1, √2]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [choleskyDecomposition] !![4, 2; 2, 3]

/--
Output (Cholesky factorization): L = !![√2, 0, 0; √2/2, √6/2, 0; 0, √6/3, 2√3/3]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [choleskyDecomposition] !![2, 1, 0; 1, 2, 1; 0, 1, 2]

-- The search for square factors stops at `10 ^ 6`, and not at the cube root of the pivot.
/--
Output (Cholesky factorization): L = !![√1000000000000000000000000000057]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [choleskyDecomposition] !![10^30 + 57]

/--
info: Try this:
  [apply] example :
      !![4, 2; 2, 3] = !![2, 0; 1, √2] * !![2, 0; 1, √2].transpose ∧
        !![2, 0; 1, √2].IsLowerTriangular ∧ ∀ (i : Fin 2), 0 < !![2, 0; 1, √2] i i := by
    cas
-/
#guard_msgs (whitespace := lax, substring := true) in
set_option cas.suggest true in
#cas [choleskyDecomposition] !![4, 2; 2, 3]

/-- The real matrix `!![4, 2; 2, 3]` is `L * Lᵀ` for a lower triangular `L` with a positive
diagonal. -/
theorem cholesky_two : ∃ L : Matrix (Fin 2) (Fin 2) ℝ, !![4, 2; 2, 3] = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas

/--
info: 'CAS.Examples.Reference.Cholesky.cholesky_two' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cholesky_two

/-- The same with the factor written out. -/
example : !![(4 : ℝ), 2; 2, 3] = !![2, 0; 1, √2] * Matrix.transpose !![2, 0; 1, √2] ∧
    Matrix.IsLowerTriangular !![2, 0; 1, √2] ∧ ∀ i, 0 < !![2, 0; 1, √2] i i := by
  cas

/-- The clauses may come in any order, a condition may be missing, the equation may be either way
round, and the triangularity may be the `Matrix.BlockTriangular` that it abbreviates. -/
example : ∃ L : Matrix (Fin 3) (Fin 3) ℝ, L.BlockTriangular OrderDual.toDual ∧
    L * L.transpose = !![2, 1, 0; 1, 2, 1; 0, 1, 2] := by
  cas

/-- The matrix may be a numeral, here twice the identity. -/
example : ∃ L : Matrix (Fin 2) (Fin 2) ℝ, 2 = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas

/--
info: Try this:
  [apply] #cas [ldlDecomposition] !![1, 2; 2, 1]
---
error: choleskyDecomposition: the matrix is not positive definite, xᵀAx ≤ 0 for x = [-2, 1];
use #cas [ldlDecomposition] !![1, 2; 2, 1]
-/
#guard_msgs (whitespace := lax) in
#cas [choleskyDecomposition] !![1, 2; 2, 1]

-- This symmetric matrix has no factorization `L D Lᵀ` either.
/--
info: Try this:
  [apply] #cas [pluDecomposition] !![0, 1; 1, 0]
---
error: choleskyDecomposition: the matrix is not positive definite, xᵀAx ≤ 0 for x = [1, 0];
use #cas [pluDecomposition] !![0, 1; 1, 0]
-/
#guard_msgs (whitespace := lax) in
#cas [choleskyDecomposition] !![0, 1; 1, 0]

/--
choleskyDecomposition: the matrix is not symmetric, the entries (0, 1) and (1, 0) differ;
use #cas [pluDecomposition] !![1, 2; 3, 4]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [choleskyDecomposition] !![1, 2; 3, 4]

/--
choleskyDecomposition: the matrix must be square
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [choleskyDecomposition] !![1, 2, 3; 4, 5, 6]

-- `cas` refuses for the same reason as the mode.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas Cholesky factorization: the matrix is not positive definite, xᵀAx ≤ 0 for x = [-2, 1];
  use #cas [ldlDecomposition] !![1, 2; 2, 1]
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ L : Matrix (Fin 2) (Fin 2) ℝ, !![1, 2; 2, 1] = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas

-- Over `ℚ` the statement is not that of the command, since `L` has square roots.
/--
error: cas could not prove this statement of a `#cas` command.
Command theorem route:
  cas matrix factorization: expected `A = L * U`, `σ.permMatrix ℚ * A = L * U` or
  `A = L * diagonal d * Lᵀ` for matrices over `ℚ`, or `A = L * Lᵀ` or `A = Q * R` with
  `Qᵀ * Q = 1` over `ℝ`
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ L : Matrix (Fin 2) (Fin 2) ℚ, !![4, 2; 2, 3] = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas

-- A factor that makes the statement false is refuted with a proof.
/--
error: this goal is false: cas proved
  ¬!![4, 2; 2, 3] = !![2, 0; 1, √3] * !![2, 0; 1, √3].transpose
-/
#guard_msgs (error) in
example : !![(4 : ℝ), 2; 2, 3] = !![2, 0; 1, √3] * Matrix.transpose !![2, 0; 1, √3] ∧
    Matrix.IsLowerTriangular !![2, 0; 1, √3] ∧ ∀ i, 0 < !![2, 0; 1, √3] i i := by
  cas

/--
error: this goal is false: cas proved
  ¬∀ (i : Fin 2), 0 < !![2, 0; 1, -√2] i i
-/
#guard_msgs (error) in
example : !![(4 : ℝ), 2; 2, 3] = !![2, 0; 1, -√2] * Matrix.transpose !![2, 0; 1, -√2] ∧
    Matrix.IsLowerTriangular !![2, 0; 1, -√2] ∧ ∀ i, 0 < !![2, 0; 1, -√2] i i := by
  cas

end CAS.Examples.Reference.Cholesky
