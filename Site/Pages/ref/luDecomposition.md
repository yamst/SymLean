+++
id = "luDecomposition"
kind = "mode"
title = "luDecomposition"
summary = "The factorization A = L U of a square matrix with rational entries, without row exchanges, with L unit lower triangular and U upper triangular."
forms = ["CAS.Command.casLUDecompositionCommand"]
see_also = ["pluDecomposition", "rowReduce", "det", "positiveDefinite"]
tutorials = ["proving"]
+++

::: usage
`#cas [luDecomposition] ‹A›`
: factors the square matrix ‹A› with rational entries as `‹A› = L * U` by Gaussian elimination without row exchanges, and proves `‹A› = L * U ∧ L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id`.
:::

The LU factorization is Gaussian elimination written down: $U$ is the matrix that elimination leaves behind, and $L$ records the multipliers it used. The theorem states the factorization about Mathlib’s matrices, with the triangular shapes in Mathlib’s terms: `U.BlockTriangular id` says that $u_{ij} = 0$ whenever $j < i$, and `L.BlockTriangular OrderDual.toDual` that $l_{ij} = 0$ whenever $i < j$, as in `Matrix.det_of_upperTriangular` and `Matrix.det_of_lowerTriangular`.

## Details and Options

- ‹A› is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- The factors are a certificate. Elimination proposes them, and the kernel checks the product and the three conditions on $L$ and $U$ by evaluation.
- The elimination makes no row exchanges. A zero pivot whose column below it is zero is kept, so a singular matrix can still factor. A zero pivot above a nonzero entry stops the elimination, and the mode refuses with the column and the row where it stopped, and offers `#cas [pluDecomposition]` with the same matrix in place of the command. [[pluDecomposition]] exchanges rows and factors every square matrix.
- A refusal does not prove that the matrix has no LU factorization. After an earlier zero pivot, the column of $L$ there is free, and another choice can continue where the elimination stops, as the last example below shows.
- In a proof, `cas` proves the same statement, with the factors written out or with `∃ L U`, and then finds them as the mode does. The clauses may come in any order, and the equation either way round (`L * U = ‹A›`). Over another field than `ℚ`, or with other clauses, the statement is not this one, and `cas` leaves it to its other routes.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, when that example elaborates in your file to the same statement.

## Examples

### Basic Examples

The multiplier of the second row is $2$, and it is the entry below the diagonal of $L$:

```lean
#cas [luDecomposition] !![2, 1; 4, 5]
```

---

A $3 \times 3$ matrix. The diagonal of $U$ holds the pivots, and their product is the determinant, $-3$:

```lean
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```

### Scope

A singular matrix factors too. The last pivot is $0$:

```lean
#cas [luDecomposition] !![1, 2; 2, 4]
```

---

A zero pivot with zeros below it is kept, and the elimination goes on:

```lean
#cas [luDecomposition] !![0, 1; 0, 2]
```

### Applications

In a proof, `cas` finds the factors of the first example:

```lean
theorem lu_two : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ, !![2, 1; 4, 5] = L * U ∧
    L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id := by
  cas

#print axioms lu_two
```

---

With `cas.suggest`, the report ends with the theorem as an `example`, ready to paste:

```lean
set_option cas.suggest true in
#cas [luDecomposition] !![2, 1; 4, 5]
```

### Properties and Relations

The determinant is the product of the pivots, here $1 \cdot (-3) \cdot 1$:

```lean
#cas [det] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```

### Possible Issues

This matrix has no LU factorization: the corner of $L U$ is $u_{00}$, and the entry below it is $l_{10} u_{00}$, so both would be $0$. [[pluDecomposition]] factors it after a row exchange:

```lean error
#cas [luDecomposition] !![0, 1; 1, 0]
```

```lean
#cas [pluDecomposition] !![0, 1; 1, 0]
```

---

Here the first column is zero, and the elimination keeps $L$’s first column as it is. The pivot of column $1$ is then $0$ above a $1$, so the mode refuses:

```lean error
#cas [luDecomposition] !![0, 1, 0; 0, 0, 0; 0, 1, 1]
```

The matrix has an LU factorization all the same, with the multiplier $-1$ in the free column, and `cas` checks it when the factors are written out:

```lean
example :
    !![(0 : ℚ), 1, 0; 0, 0, 0; 0, 1, 1] =
      !![1, 0, 0; -1, 1, 0; 0, 1, 1] * !![0, 1, 0; 0, 1, 0; 0, 0, 1] ∧
    Matrix.BlockTriangular !![(1 : ℚ), 0, 0; -1, 1, 0; 0, 1, 1] OrderDual.toDual ∧
    (∀ i, !![(1 : ℚ), 0, 0; -1, 1, 0; 0, 1, 1] i i = 1) ∧
    Matrix.BlockTriangular !![(0 : ℚ), 1, 0; 0, 1, 0; 0, 0, 1] id := by
  cas
```

---

The factorization is for square matrices only:

```lean error
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6]
```
