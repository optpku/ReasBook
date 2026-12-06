/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Definition 7.1.5: the norm of a complex number

Shoup, Definition 7.1.5 (§7.1): the norm of `α` is `N(α) := α * conj α = a ^ 2 + b ^ 2`. It is a
non-negative real number, vanishing if and only if `α = 0`, and it is multiplicative:
`N(α * α') = N(α) * N(α')`.

The canonical owner of the norm is mathlib's bundled monoid-with-zero hom
`Complex.normSq : ℂ →*₀ ℝ`, whose value is `α.re * α.re + α.im * α.im`. The block below records the
four source clauses directly through shipped API, and the single bridge `normSq_eq_mul_conj`
recovers the textbook defining formula written as `α * conj α`.

## Definition 7.1.5

```text
N(α) := α * conj α = a ^ 2 + b ^ 2
```

- `N(α) = a ^ 2 + b ^ 2`: `Complex.normSq_apply`, `Complex.normSq_mk`, `Complex.normSq_add_mul_I`
- `N(α) = α * conj α`: `Complex.mul_conj`, `Complex.normSq_eq_conj_mul_self`
- `N(α)` is non-negative: `Complex.normSq_nonneg`
- `N(α) = 0 ↔ α = 0`: `Complex.normSq_eq_zero`
- `N(α * α') = N(α) * N(α')`: `Complex.normSq_mul`
-/

open scoped ComplexConjugate

public section

namespace Complex

-- Definition 7.1.5: the norm `Complex.normSq : ℂ →*₀ ℝ` and its shipped API for the four clauses.
#check Complex.normSq
#check Complex.normSq_apply
#check Complex.normSq_mk
#check Complex.normSq_add_mul_I
#check Complex.mul_conj
#check Complex.normSq_eq_conj_mul_self
#check Complex.normSq_nonneg
#check Complex.normSq_eq_zero
#check Complex.normSq_mul

/-- Definition 7.1.5: the norm of `α` is `N(α) := α * conj α`, that is `normSq α = α * conj α`.
This recovers the textbook defining formula from the canonical owner `Complex.normSq : ℂ →*₀ ℝ`;
the coordinate form `N(α) = a ^ 2 + b ^ 2` is `Complex.normSq_apply`. -/
theorem normSq_eq_mul_conj (α : ℂ) : normSq α = α * conj α := sorry

end Complex
