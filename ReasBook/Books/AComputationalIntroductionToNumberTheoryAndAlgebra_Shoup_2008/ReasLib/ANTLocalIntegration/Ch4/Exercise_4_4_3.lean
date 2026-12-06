/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Mul

/-!
# Exercise 4.4.3 (Shoup §4.4, equations (4.3)–(4.6))

Source: for every integer `n > 1` and all `r, t = 1, …, m`,
`c_{rt} ≡ ∑_{s = 1}^{m} a_{rs} b_{st} (mod n)` (4.3). If integers `c'_{rt}` satisfy the same
congruence (4.4), if `-n/2 ≤ c'_{rt} < n/2` and `n > 2 * M'` (4.5), then `c_{rt} = c'_{rt}` (4.6),
where `c_{rt}` is the `(r, t)` entry of `C := AB` and `M' := M ^ 2 * m` is the entry bound of §4.4
obtained from `|a_{rs}| ≤ M` and `|b_{st}| ≤ M`.

## Formalization

The true entry is not an extra hypothesis: it is the concrete product entry `(A * B) r t`, and the
source's entry bound `|c_{rt}| ≤ M'` is derived from the bounds on `A` and `B` inside the proof.
The computed value `c'` requires the explicit bound `|c'| ≤ M'`: the balanced interval alone
does not bound `c'` by `M'`, and without it the conclusion fails (for example `m = 1`, `M = 1`,
`A = B = !![1]`, `n = 10`, `c' = 3`). This bound is implicit in the source paragraph, where the
computed representatives are taken in the balanced range determined by `M'`.
The item has a single labeled conclusion. The congruence-to-divisibility and
multiple-smaller-than-modulus facts reuse `Int.ModEq.dvd` and `Int.eq_zero_of_abs_lt_dvd`
from mathlib rather than new project owners. Statements only: the proof body is `:= sorry`.
-/

public section

namespace Matrix

/-- Exercise 4.4.3 [source conclusion (4.6) from (4.3), (4.4) and (4.5)]: let `A` and `B` be
`m × m` integer matrices, with every entry of `A` and of `B` of absolute value at most `M`, so
that the entries of `C := A * B` are bounded in absolute value by `M' := M ^ 2 * m`. If `n > 1` and
`n > 2 * M'`, and the computed integer `c'` satisfies (4.4) `c' ≡ (A * B) r t [ZMOD n]` and the
balanced interval (4.5) `-n/2 ≤ c' < n/2`, then `c'` is exactly the source's entry `c_{rt}` of
`C := AB`, i.e. `(A * B) r t = c'`. The additional hypothesis `|c'| ≤ M'` bounds the computed
value `c'`; it is required for the balanced-representative argument and is implicit in the source
paragraph. -/
theorem eq_of_modEq_of_balanced {m : ℕ} (M : ℤ) (A B : Matrix (Fin m) (Fin m) ℤ)
    (r t : Fin m) {n c' : ℤ} (hn : 1 < n) (hA : ∀ i j : Fin m, |A i j| ≤ M)
    (hB : ∀ i j : Fin m, |B i j| ≤ M)
    (hn' : 2 * (M ^ 2 * (m : ℤ)) < n)
    (hmod : c' ≡ (A * B) r t [ZMOD n]) (hlo : -n ≤ 2 * c') (hhi : 2 * c' < n) :
    (A * B) r t = c' :=
  sorry

end Matrix

-- Canonical anchors for this item: the source's congruence (4.4) and conclusion (4.6), and the
-- mathlib primitives through which the argument crosses congruence, divisibility, and the bound.
#check Matrix.eq_of_modEq_of_balanced
#check @Int.ModEq
#check @Int.ModEq.dvd
#check @Int.modEq_iff_dvd
#check @Int.eq_zero_of_abs_lt_dvd
#check @Finset.abs_sum_le_sum_abs
#check @Matrix.mul_apply

end
