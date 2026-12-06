/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Real.Basic

/-!
# Example 7.2.14: `ℚ` is a subring of `ℝ`

Shoup, Example 7.23 (§7.1.3): `ℚ` is a subring of `ℝ`. In mathlib a subring is the bundled
`Subring ℝ`, so the source's concrete subset is the range of the canonical ring inclusion
`Rat.castHom ℝ : ℚ →+* ℝ`, obtained explicitly as `(Rat.castHom ℝ).range` rather than by an
existential choice. The companions below record the source's three Definition 7.8 conditions
for this subring, the membership specification, and the faithfulness of the inclusion.
-/

public section

namespace Ch7

/-- Example 7.2.14: `ℚ` is a subring of `ℝ`; in Lean, the source's concrete subset is
`ratSubringReal : Subring ℝ := (Rat.castHom ℝ).range`, the image of the canonical ring
inclusion `Rat.castHom ℝ : ℚ →+* ℝ` (Shoup Example 7.23, Definition 7.8). -/
noncomputable def ratSubringReal : Subring ℝ :=
  (Rat.castHom ℝ).range

/-- Membership in `ratSubringReal`: a real `x` is the image of a rational number. -/
theorem mem_ratSubringReal_iff (x : ℝ) :
    x ∈ ratSubringReal ↔ ∃ q : ℚ, (q : ℝ) = x :=
  sorry

/-- Additive closure for the rationals viewed as a subring of `ℝ` (Definition 7.8 (i)). -/
theorem ratSubringReal_add_mem {a b : ℝ} (ha : a ∈ ratSubringReal)
    (hb : b ∈ ratSubringReal) : a + b ∈ ratSubringReal :=
  sorry

/-- Zero belongs to the rationals viewed as a subring of `ℝ` (Definition 7.8 (i)). -/
theorem ratSubringReal_zero_mem : (0 : ℝ) ∈ ratSubringReal :=
  sorry

/-- Negation closure for the rationals viewed as a subring of `ℝ` (Definition 7.8 (i)). -/
theorem ratSubringReal_neg_mem {a : ℝ} (ha : a ∈ ratSubringReal) : -a ∈ ratSubringReal :=
  sorry

/-- The rationals, viewed as a subring of `ℝ`, are closed under multiplication
(Definition 7.8 (ii)). -/
theorem ratSubringReal_mul_mem {a b : ℝ} (ha : a ∈ ratSubringReal)
    (hb : b ∈ ratSubringReal) : a * b ∈ ratSubringReal :=
  sorry

/-- The identity `1_ℝ` belongs to the rationals viewed as a subring of `ℝ`
(Definition 7.8 (iii)). -/
theorem ratSubringReal_one_mem : (1 : ℝ) ∈ ratSubringReal :=
  sorry

/-- The inclusion `ℚ → ℝ` is injective, so `ratSubringReal` is a faithful copy of `ℚ` inside `ℝ`
and not a collapsed image. -/
theorem ratSubringReal_injective : Function.Injective (Rat.castHom ℝ) :=
  sorry

end Ch7

end

#check @Rat.castHom
#check @Rat.cast_injective
#check @RingHom.range
#check @Subring.zero_mem
#check @Subring.one_mem
#check @Subring.add_mem
#check @Subring.neg_mem
#check @Subring.mul_mem
#check @Ch7.ratSubringReal
#check @Ch7.mem_ratSubringReal_iff
#check @Ch7.ratSubringReal_add_mem
#check @Ch7.ratSubringReal_zero_mem
#check @Ch7.ratSubringReal_neg_mem
#check @Ch7.ratSubringReal_mul_mem
#check @Ch7.ratSubringReal_one_mem
#check @Ch7.ratSubringReal_injective
