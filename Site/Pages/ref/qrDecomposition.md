+++
id = "qrDecomposition"
kind = "mode"
title = "qrDecomposition"
summary = "The QR factorization A = Q R over ℝ of a matrix with rational entries and at least as many rows as columns, with orthonormal columns in Q, R upper triangular, and the square roots written exactly."
forms = ["CAS.Command.casQRDecompositionCommand"]
see_also = ["choleskyDecomposition", "leastSquares", "luDecomposition"]
tutorials = ["proving"]
+++

::: usage
`#cas [qrDecomposition] ‹A›`
: factors the matrix ‹A› with rational entries as `‹A› = Q * R` over $\mathbb{R}$, and proves `‹A› = Q * R ∧ Q.transpose * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i, 0 ≤ R i i`.
:::

The columns of $Q$ are what the Gram–Schmidt process makes of the columns of ‹A›: take away from each column its projection on the columns before it, then divide by the length. $R$ records how to get back. Only the lengths need square roots, one for each column, so every entry in column $j$ of $Q$ and in row $j$ of $R$ is a rational multiple of the same square root. The report writes each one exactly, as [[choleskyDecomposition]] does.

## Details and Options

- ‹A› is a matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]` with at least as many rows as columns. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- For an $m \times n$ matrix ‹A›, $Q$ is $m \times n$ and $R$ is $n \times n$. This is the reduced factorization, also called the thin one. `Q.transpose * Q = 1` says that the columns of $Q$ are orthonormal. For a square ‹A› it makes $Q$ an orthogonal matrix.
- When the columns of ‹A› are independent, the diagonal of $R$ is positive, and this is the only such factorization.
- A column of ‹A› that depends on the ones before it gives a zero row in $R$, so the number of positive diagonal entries is the rank. That column of $Q$ is a unit vector orthogonal to all the columns of ‹A›, made from the first vector of the standard basis that works. SymPy and Mathematica leave these columns and rows out instead.
- The theorem is about Mathlib’s `Matrix (Fin m) (Fin n) ℝ`, with `Real.sqrt` in the entries. `R.IsUpperTriangular` says that $r_{ij} = 0$ whenever $j < i$, as in [[luDecomposition]].
- The factors are a certificate. The Gram–Schmidt process proposes them. The kernel cannot evaluate a real square root, so the proof goes entry by entry, where the square roots cancel because $\sqrt k \cdot \sqrt k = k$.
- The square factors of $k$ are found by trial division up to $10^6$, so a $k$ above $10^{18}$ may keep one.
- In a proof, `cas` proves the same statement over `ℝ`, in the forms that [[luDecomposition]] lists, as long as `Q.transpose * Q = 1` is one of the clauses. It finds the factors of `∃ Q R` as the mode does, also for `∀ i, 0 < R i i` when the columns are independent. It checks factors written out with entries as the mode prints them, and when a clause fails it proves the goal false.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, as for [[luDecomposition]].

## Examples

### Basic Examples

The first column has length $\sqrt2$:

```lean
#cas [qrDecomposition] !![1, 1; 1, 2]
```

---

A matrix with three rows and two columns. $Q$ has the same shape, and $R$ is square:

```lean
#cas [qrDecomposition] !![1, 0; 1, 1; 1, 2]
```

### Scope

When all the lengths are rational, so are the factors:

```lean
#cas [qrDecomposition] !![12, -51, 4; 6, 167, -68; -4, 24, -41]
```

---

The second column is twice the first. It gives a zero row in $R$, and the second column of $Q$ is orthogonal to both:

```lean
#cas [qrDecomposition] !![1, 2; 2, 4]
```

### Applications

In a proof, `cas` finds $Q$ and $R$, square roots included:

```lean
theorem qr_three : ∃ (Q : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    !![1, 0; 1, 1; 1, 2] = Q * R ∧ Q.transpose * Q = 1 ∧
    R.IsUpperTriangular ∧ ∀ i, 0 < R i i := by
  cas

#print axioms qr_three
```

---

With `cas.suggest`, the report ends with the theorem as an `example`, ready to paste:

```lean
set_option cas.suggest true in
#cas [qrDecomposition] !![1, 1; 1, 2]
```

### Properties and Relations

If $A = Q R$, then $A^T A = R^T R$. So $R^T$ is the factor that [[choleskyDecomposition]] finds for $A^T A$, here $\begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix}$ for the first example:

```lean
#cas [choleskyDecomposition] !![2, 3; 3, 5]
```

---

The $x$ for which $A x$ is closest to $b$ solves $R x = Q^T b$ when the columns of $A$ are independent. [[leastSquares]] finds it without square roots:

```lean
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])
```

### Possible Issues

Three columns with two entries each cannot be orthonormal, so a matrix with more columns than rows is refused:

```lean error
#cas [qrDecomposition] !![1, 2, 3; 4, 5, 6]
```
