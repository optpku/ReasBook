/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_2_RatMod
public import Mathlib.Data.Int.GCD

/-!
# The class of a rational number in `ZMod N`

For a rational number `s` and a modulus `N` with `[NeZero N]`, `Rat.zmod s N` is the class of
the numerator `s.num` in `ZMod N`. Because `s.num` determines the rational number, this class
depends only on `s`, and it is the class that the canonical residue `Int.ratMod s N` represents.
For a fraction `s = b / a` whose denominator `a` is a unit modulo `N`, this class is
`b * a⁻¹`.
-/

public section

open Int

namespace Rat

/-- The class of a rational number `s` modulo `N`: the image of the reduced numerator `s.num`
in `ZMod N`. -/
def zmod (s : ℚ) (N : ℕ) : ZMod N :=
  (s.num : ZMod N)

/-- The defining formula for `Rat.zmod`. -/
theorem zmod_def (s : ℚ) (N : ℕ) : zmod s N = (s.num : ZMod N) :=
  sorry

/-- `Rat.zmod` depends only on the rational number `s`, not on the fraction representing it. -/
theorem zmod_eq_of_eq {s t : ℚ} (N : ℕ) (h : s = t) : zmod s N = zmod t N :=
  sorry

/-- The class of `1 / a` is the class of the canonical modular inverse value
`Int.ModEq.invValue N a` when `a` is coprime to `N`. -/
theorem zmod_inv_eq_invValue {a : ℤ} {N : ℕ} [NeZero N] (hcop : Int.gcd a N = 1) :
    zmod ((1 : ℚ) / (a : ℚ)) N = ((Int.ModEq.invValue N a : ℤ) : ZMod N) :=
  sorry

/-- For `s = b / a` with `a` a unit modulo `N`, the class of `s` is `b * a⁻¹` in `ZMod N`. -/
theorem zmod_div_eq_mul_inv {a b : ℤ} {N : ℕ} (hcop : Int.gcd a N = 1) :
    zmod ((b : ℚ) / (a : ℚ)) N = (b : ZMod N) * (a : ZMod N)⁻¹ :=
  sorry

end Rat

end
