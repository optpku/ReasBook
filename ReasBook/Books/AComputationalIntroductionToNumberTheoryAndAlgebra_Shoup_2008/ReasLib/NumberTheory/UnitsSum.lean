/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.IntegralDomain

/-!
# Sums of the units modulo a prime

For an odd prime `p`, the residue ring `ZMod p` is a field, so the unit group `(ZMod p)ˣ` is the
multiplicative group of nonzero residues, and inversion permutes it. Writing `β` both for a unit and
for the residue class it represents, the sum of the residues `β` over `(ZMod p)ˣ` is `0`, the sum of
the residues `β⁻¹` is `0` as well, and hence the two sums coincide:

`∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p) = ∑ β : (ZMod p)ˣ, (β : ZMod p) = 0`.

The vanishing of the sum of the residues is the specialization of `sum_hom_units_eq_zero` to the
coercion `(ZMod p)ˣ →* ZMod p`, which is nontrivial exactly when `p ≠ 2`; the inverse sum follows
from invariance of the sum under the unit-group inversion. Both statements fail for `p = 2`, where
the unit group is trivial and its sum is `1`.
-/

public section

namespace ZMod

/-- For an odd prime `p`, the sum of the units modulo `p` vanishes,
`∑ β : (ZMod p)ˣ, (β : ZMod p) = 0`. -/
theorem sum_units_eq_zero {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    (∑ β : (ZMod p)ˣ, (β : ZMod p)) = 0 :=
  sorry

/-- For an odd prime `p`, the sum of the inverses of the units modulo `p` vanishes,
`∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p) = 0`. -/
theorem sum_units_inv_eq_zero {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    (∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p)) = 0 :=
  sorry

/-- For an odd prime `p`, the sum of the inverses of the units modulo `p` equals the sum of the
units, `∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p) = ∑ β : (ZMod p)ˣ, (β : ZMod p)`. -/
theorem sum_units_inv_eq_sum_units {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    (∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p)) = ∑ β : (ZMod p)ˣ, (β : ZMod p) :=
  sorry

end ZMod

end
