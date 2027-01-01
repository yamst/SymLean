+++
id = "choleskyDecomposition"
kind = "mode"
title = "choleskyDecomposition"
summary = "The Cholesky factorization A = L Lᵀ over ℝ of a positive definite matrix with rational entries, with the square roots in L written exactly."
forms = ["CAS.Command.casCholeskyDecompositionCommand"]
see_also = ["ldlDecomposition", "positiveDefinite", "luDecomposition", "qrDecomposition"]
tutorials = ["proving"]
+++

::: usage
`#cas [choleskyDecomposition] ‹A›`
: factors the positive definite matrix ‹A› with rational entries as `‹A› = L * Lᵀ` over $\mathbb{R}$, and proves `‹A› = L * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, 0 < L i i`.
:::

The Cholesky factor of a rational matrix usually has square roots in it: $\begin{pmatrix} 4 & 2 \\ 2 & 3 \end{pmatrix} = L L^T$ with $L = \begin{pmatrix} 2 & 0 \\ 1 & \sqrt2 \end{pmatrix}$. They are tame, though. If $A = L_0 D L_0^T$ is the factorization of [[ldlDecomposition]], then $L = L_0 \operatorname{diag}(\sqrt{d_0}, \sqrt{d_1}, \dots)$, so every entry of a column of $L$ is a rational multiple of the same square root. The report writes each one exactly, as `c √m`, as the eigenvalues of [[eigenvalues]] are written.

## Details and Options

- ‹A› is a symmetric matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- ‹A› must be positive definite, which is exactly when there is such a factorization. Otherwise the mode refuses, with the entries that differ when ‹A› is not symmetric, or with a rational vector $x \ne 0$ such that $x^T A x \le 0$. It offers the command of another factorization of ‹A› in place of this one: `#cas [ldlDecomposition]` when there is one, and `#cas [pluDecomposition]` otherwise.
- The theorem is about Mathlib’s `Matrix (Fin n) (Fin n) ℝ`, with `Real.sqrt` in the entries of $L$. `L.IsLowerTriangular` says that $l_{ij} = 0$ whenever $i < j$, as in [[luDecomposition]].
- The factor is a certificate. Elimination proposes it. The kernel cannot evaluate a real square root, so the proof goes entry by entry: each entry of $L L^T$ is a sum of products of two entries of the same column, which are rational because $\sqrt m \cdot \sqrt m = m$.
- The square factors of $m$ are found by trial division up to $10^6$, so an $m$ above $10^{18}$ may keep one.
- In a proof, `cas` proves the same statement over `ℝ`, in the forms that [[luDecomposition]] lists. It finds the factor of `∃ L` as the mode does. It checks an $L$ written out with entries as the mode prints them, and when a clause fails it proves the goal false.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, as for [[luDecomposition]].

## Examples

### Basic Examples

The square root of the second pivot, $2$, appears in $L$:

```lean
#cas [choleskyDecomposition] !![4, 2; 2, 3]
```

---

Three pivots, $2$, $\tfrac32$ and $\tfrac43$, give three square roots:

```lean
#cas [choleskyDecomposition] !![2, 1, 0; 1, 2, 1; 0, 1, 2]
```

### Scope

When every pivot is a square, $L$ is rational:

```lean
#cas [choleskyDecomposition] !![4, 2; 2, 5]
```

---

A $1 \times 1$ matrix:

```lean
#cas [choleskyDecomposition] !![9]
```

### Applications

In a proof, `cas` finds $L$, square roots included:

```lean
theorem cholesky_three : ∃ L : Matrix (Fin 3) (Fin 3) ℝ,
    !![2, 1, 0; 1, 2, 1; 0, 1, 2] = L * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, 0 < L i i := by
  cas

#print axioms cholesky_three
```

---

With `cas.suggest`, the report ends with the theorem as an `example`, ready to paste:

```lean
set_option cas.suggest true in
#cas [choleskyDecomposition] !![4, 2; 2, 3]
```

### Properties and Relations

The factorization of [[ldlDecomposition]] has the same $L$ without the square roots:

```lean
#cas [ldlDecomposition] !![2, 1, 0; 1, 2, 1; 0, 1, 2]
```

### Possible Issues

A matrix that is not positive definite has no Cholesky factorization. The vector $x$ in the message has $x^T A x = -3$:

```lean error
#cas [choleskyDecomposition] !![1, 2; 2, 1]
```

---

A positive semidefinite matrix is refused too, with an $x \ne 0$ where $x^T A x = 0$:

```lean error
#cas [choleskyDecomposition] !![1, 1; 1, 1]
```
