/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_2_RatMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_2_RatZMod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Units

/-! Definition 2.3.2. Rational residues with denominator invertible modulo the positive modulus. -/

@[expose] public section

noncomputable section

namespace Ch2.RationalResidue

/-- The class of a rational number is numerator times the inverse of its denominator.
The source uses this operation when the denominator is coprime to the modulus. -/
def residueClass (s : ℚ) (N : ℕ) : ZMod N :=
  (s.num : ZMod N) * (s.den : ZMod N)⁻¹

/-- The representative in the interval of integers [0,N). -/
def ratMod (s : ℚ) (N : ℕ) [NeZero N] : ℤ :=
  (residueClass s N).val

/-- The rational residue is the unique in-range solution to the defining congruence. -/
theorem ratMod_div_spec {a b : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hcop : Int.gcd a N = 1) :
    a * ratMod ((b : ℚ) / a) N ≡ b [ZMOD N] ∧
      0 ≤ ratMod ((b : ℚ) / a) N ∧ ratMod ((b : ℚ) / a) N < N := by
  sorry

/-- Uniqueness refers to the congruence and the complete interval, with no chosen representative premise. -/
theorem ratMod_div_unique {a b z : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hcop : Int.gcd a N = 1)
    (hz : a * z ≡ b [ZMOD N]) (hz₀ : 0 ≤ z) (hzN : z < N) :
    z = ratMod ((b : ℚ) / a) N := by
  sorry

/-- The residue class agrees with the fraction's numerator times denominator inverse. -/
theorem residueClass_div {a b : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hcop : Int.gcd a N = 1) :
    residueClass ((b : ℚ) / a) N = (b : ZMod N) * (a : ZMod N)⁻¹ := by
  sorry

/-- Equal presentations of a rational number give the same residue representative. -/
theorem ratMod_fraction_independent {a b c d : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hc : c ≠ 0)
    (hcop_a : Int.gcd a N = 1) (hcop_c : Int.gcd c N = 1)
    (heq : (b : ℚ) / a = (d : ℚ) / c) :
    ratMod ((b : ℚ) / a) N = ratMod ((d : ℚ) / c) N := by
  exact congrArg (fun s : ℚ => ratMod s N) heq

/-- The notation for the modular inverse is the residue of the reciprocal. -/
theorem inverse_residue_spec {a : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hcop : Int.gcd a N = 1) :
    a * ratMod ((1 : ℚ) / a) N ≡ 1 [ZMOD N] ∧
      0 ≤ ratMod ((1 : ℚ) / a) N ∧ ratMod ((1 : ℚ) / a) N < N := by
  sorry

/-- The reciprocal residue agrees with the existing in-range modular-inverse representative. -/
theorem inverse_residue_eq_invValue {a : ℤ} {N : ℕ} [NeZero N]
    (ha : a ≠ 0) (hcop : Int.gcd a N = 1) :
    ratMod ((1 : ℚ) / a) N = Int.ModEq.invValue N a := by
  sorry

end Ch2.RationalResidue
