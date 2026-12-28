+++
id = "ldlDecomposition"
kind = "mode"
title = "ldlDecomposition"
summary = "The factorization A = L D Lᵀ of a symmetric matrix with rational entries, without row exchanges, with L unit lower triangular and D diagonal."
forms = ["CAS.Command.casLDLDecompositionCommand"]
see_also = ["choleskyDecomposition", "luDecomposition", "positiveDefinite"]
tutorials = ["proving"]
+++

::: usage
`#cas [ldlDecomposition] ‹A›`
: factors the symmetric matrix ‹A› with rational entries as `‹A› = L * diagonal d * Lᵀ`, without row exchanges, and proves `‹A› = L * Matrix.diagonal d * L.transpose ∧ L.IsLowerTriangular ∧ ∀ i, L i i = 1`.
:::

For a symmetric matrix, the $U$ of [[luDecomposition]] is $D L^T$, so $L$ and the pivots $d$ carry the whole factorization. Everything stays rational, unlike Cholesky’s $L L^T$, which needs the square roots of the pivots. The signs of the pivots are the signs of the eigenvalues, counted with multiplicity (Sylvester’s law of inertia), so `ldlDecomposition` also tells you whether a symmetric matrix is positive definite. The theorem states the triangular shape in Mathlib’s terms: `L.IsLowerTriangular`, which abbreviates `L.BlockTriangular OrderDual.toDual`, says that $l_{ij} = 0$ whenever $i < j$.

## Details and Options

- ‹A› is a symmetric matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`. ‹A› need not be positive definite, and the entries of $d$ may be negative or $0$.
- The factors are a certificate. Elimination proposes them, and the kernel checks the product and the two conditions on $L$ by evaluation.
- The mode makes no row exchanges, since they would break the symmetry. It finds a factorization whenever there is one.
- When ‹A› is not symmetric, or a row cannot be cleared, the mode refuses, names the entries that differ or the row, numbered from 0, and offers `#cas [pluDecomposition]` with the same matrix in place of the command. The refusal is not a proof that no factorization exists.
- In a proof, `cas` proves the same statement, in the forms that [[luDecomposition]] lists. It finds the factors of `∃ L d` as the mode does. It checks factors written out, and when a clause fails it proves the goal false.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, as for [[luDecomposition]].

## Examples

### Basic Examples

A positive definite matrix. Both pivots are positive:

```lean
#cas [ldlDecomposition] !![4, 2; 2, 3]
```

---

An indefinite matrix. The second pivot is negative, and so is one eigenvalue:

```lean
#cas [ldlDecomposition] !![1, 2; 2, 1]
```

### Scope

A singular matrix has a zero pivot:

```lean
#cas [ldlDecomposition] !![1, 2; 2, 4]
```

---

The second difference matrix, whose pivots are $(k + 1)/k$:

```lean
#cas [ldlDecomposition] !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]
```

### Applications

In a proof, `cas` finds $L$ and $d$ of the first example:

```lean
theorem ldl_two : ∃ (L : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    !![4, 2; 2, 3] = L * Matrix.diagonal d * L.transpose ∧
    L.IsLowerTriangular ∧ ∀ i, L i i = 1 := by
  cas

#print axioms ldl_two
```

---

With `cas.suggest`, the report ends with the theorem as an `example`, ready to paste:

```lean
set_option cas.suggest true in
#cas [ldlDecomposition] !![4, 2; 2, 3]
```

### Properties and Relations

The pivots of the first example are positive, and [[positiveDefinite]] agrees:

```lean
#cas [positiveDefinite] !![4, 2; 2, 3]
```

---

[[choleskyDecomposition]] scales each column of $L$ by the square root of its pivot:

```lean
#cas [choleskyDecomposition] !![4, 2; 2, 3]
```

### Possible Issues

The product $L D L^T$ is symmetric, so ‹A› has to be:

```lean error
#cas [ldlDecomposition] !![1, 2; 3, 4]
```

---

This symmetric matrix has no factorization $L D L^T$: the corner of $L D L^T$ is $d_0$, and the entry below it is $l_{10} d_0$, so both would be $0$:

```lean error
#cas [ldlDecomposition] !![0, 1; 1, 0]
```
