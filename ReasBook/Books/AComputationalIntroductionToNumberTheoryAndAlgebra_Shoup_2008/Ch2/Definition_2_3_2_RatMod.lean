/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_1_MulInverse
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# The residue `s mod N` of a rational number in `{0, …, N - 1}`

Foundation for Definition 2.3.2. For a rational number `s : ℚ` and a modulus `N` with
`[NeZero N]`, the canonical residue `Int.ratMod s N` is defined concretely as the reduced numerator
`s.num` reduced modulo `N`, so it is computable and depends only on the rational number `s`, not on
the fraction used to present it. It is the representative in `{0, …, N - 1}` of the class
`s * (s.den : ℚ)` modulo `N`; for a fraction `b / a` with denominator coprime to `N` this class is
the congruence class of `b * a⁻¹`, which is the source's computation. The companion lemmas record
the range, the integer and ZMod normal forms, fraction-independence, multiplicativity, and the
identification with `Int.ModEq.invValue` for `s = a⁻¹`.
-/

public section

open Int

namespace Int

/-- For a rational number `s` and a modulus `N` with `[NeZero N]`, `ratMod s N` is the canonical
residue of `s` in `{0, …, N - 1}`, computed as the remainder of the reduced numerator `s.num`
modulo `N`. This is the generalization of `s mod N` from integers to `s : ℚ`, independent of the
chosen fraction representation of `s`. -/
def ratMod (s : ℚ) (N : ℕ) [NeZero N] : ℤ :=
  s.num % (N : ℤ)

/-- The defining formula for `ratMod`: the reduced numerator `s.num` reduced modulo `N`. -/
theorem ratMod_def (s : ℚ) (N : ℕ) [NeZero N] :
    ratMod s N = s.num % (N : ℤ) :=
  sorry

/-- The canonical residue `ratMod s N` lies in `{0, …, N - 1}`, lower bound. -/
theorem ratMod_nonneg (s : ℚ) (N : ℕ) [NeZero N] : 0 ≤ ratMod s N :=
  sorry

/-- The canonical residue `ratMod s N` lies in `{0, …, N - 1}`, upper bound. -/
theorem ratMod_lt (s : ℚ) (N : ℕ) [NeZero N] : ratMod s N < N :=
  sorry

/-- The canonical residue is the representative of the class of the numerator:
`ratMod s N ≡ s.num [ZMOD N]`. -/
theorem ratMod_modEq_num (s : ℚ) (N : ℕ) [NeZero N] :
    ratMod s N ≡ s.num [ZMOD N] :=
  sorry

/-- The value of `ratMod s N` is the canonical representative of the class of `s.num` in
`ZMod N`. -/
theorem ratMod_eq_zmod_val (s : ℚ) (N : ℕ) [NeZero N] :
    ratMod s N = ((s.num : ZMod N)).val :=
  sorry

/-- For an integer `b`, the rational residue of `b` is the Euclidean remainder:
`ratMod (b : ℚ) N = b % N`. -/
theorem ratMod_intCast (b : ℤ) (N : ℕ) [NeZero N] : ratMod (b : ℚ) N = b % N :=
  sorry

/-- The canonical residue is zero exactly when the numerator class vanishes in `ZMod N`. -/
theorem ratMod_eq_zero_iff (s : ℚ) (N : ℕ) [NeZero N] :
    ratMod s N = 0 ↔ (s.num : ZMod N) = 0 :=
  sorry

/-- The canonical residue depends only on the rational number, hence it is invariant under
changing the fraction used to represent `s`: if `s = t` in `ℚ`, then `ratMod s N = ratMod t N`.
This is the source's assertion that `s mod N` does not depend on the particular choice of
fraction representing `s`. -/
theorem ratMod_fraction_independent {s t : ℚ} (N : ℕ) [NeZero N] (h : s = t) :
    ratMod s N = ratMod t N :=
  sorry

/-- Congruence form of fraction-independence: congruent numerators (in `ZMod N`) give equal
canonical residues. -/
theorem ratMod_congr {s t : ℚ} {N : ℕ} [NeZero N]
    (h : (s.num : ZMod N) = (t.num : ZMod N)) : ratMod s N = ratMod t N :=
  sorry

/-- Multiplicativity of the source's residue operation on numerator classes: if `x ≡ s.num` and
`y ≡ t.num` modulo `N`, then `ratMod s N * ratMod t N ≡ x * y [ZMOD N]`. -/
theorem ratMod_mul_modEq {s t : ℚ} {N : ℕ} [NeZero N] {x y : ℤ}
    (hx : x ≡ s.num [ZMOD N]) (hy : y ≡ t.num [ZMOD N]) :
    ratMod s N * ratMod t N ≡ x * y [ZMOD N] :=
  sorry

end Int

namespace Int.ModEq

/-- Definition 2.3.2 (3): for `Int.gcd a N = 1`, the residue of the rational number `a⁻¹` modulo
`N` in `{0, …, N - 1}` is the canonical modular inverse `Int.ModEq.invValue N a`. This is the
source's notation `a⁻¹ mod N`. -/
theorem ratMod_inv_eq_invValue {a : ℤ} {N : ℕ} [NeZero N] (hcop : Int.gcd a N = 1) :
    Int.ratMod ((1 : ℚ) / (a : ℚ)) N = invValue N a :=
  sorry

/-- The source's `a⁻¹ mod N`, read as `Int.ratMod (1 / a) N`, is a multiplicative inverse of `a`
modulo `N` in `{0, …, N - 1}`. -/
theorem isMulInverse_ratMod_inv {a : ℤ} {N : ℕ} [NeZero N] (hcop : Int.gcd a N = 1) :
    IsMulInverse a (Int.ratMod ((1 : ℚ) / (a : ℚ)) N) (N : ℤ) :=
  sorry

end Int.ModEq

end
