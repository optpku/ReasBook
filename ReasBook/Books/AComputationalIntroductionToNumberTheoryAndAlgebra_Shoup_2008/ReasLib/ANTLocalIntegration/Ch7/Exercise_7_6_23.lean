/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.Away.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_23_ZHalf
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Exercise 7.6.23: the subring `ℤ[1/2]` of `ℚ`

Shoup, Exercise 7.68 (§7.4 Ring homomorphisms and isomorphisms): for the subring `ℤ[1/2]` of `ℚ`,
show that `ℤ[1/2] = {a / 2 ^ i : a, i ∈ ℤ, i ≥ 0}`, that the unit group `(ℤ[1/2])ˣ` equals
`{2 ^ i : i ∈ ℤ}`, and that every non-zero ideal of `ℤ[1/2]` is of the form `(m)` for some
uniquely determined, odd integer `m`.

Mathlib does not name `ℤ[1/2]`, but it owns it as the localization of `ℤ` away from `2` realized
inside its fraction field `ℚ`, namely `Localization.subalgebra.ofField ℚ (Submonoid.powers 2)`
(a `Subalgebra ℤ ℚ`). The public carrier `Ch7.zHalf` from the sibling module
`Ch7.Exercise_7_6_23_ZHalf` fixes this canonical owner once. Each of the three source clauses is
then a thin source-faithful bridge over shipped mathlib API: the carrier description over
`Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField` and `Submonoid.mem_powers_iff`,
the unit classification over the localization-away unit API, and the principal-ideal statement over `Ideal.span`, `Ideal.mem_span_singleton`, and
`Ideal.span_singleton_eq_span_singleton`.
-/

@[expose] public section

namespace Ch7

/-- Exercise 7.6.23 (1): the subring `ℤ[1/2]` of `ℚ` consists exactly of the fractions
`a / 2 ^ n` with `a : ℤ` and exponent `n : ℕ`. This is the source's set
`{a / 2 ^ i : a, i ∈ ℤ, i ≥ 0}`, with the nonnegative integer exponent `i` written as `n`. -/
theorem exercise_7_6_23_carrier_eq_div_pow_two (x : ℚ) :
    x ∈ zHalf ↔ ∃ a : ℤ, ∃ n : ℕ, x = a / (2 : ℚ) ^ n :=
  sorry

/-- Exercise 7.6.23 (2): an element of `ℤ[1/2]` is a unit if and only if it is a power `2 ^ i` with
`i ∈ ℤ`; equivalently the unit group of `ℤ[1/2]` is `{2 ^ i : i ∈ ℤ}`. -/
-- Printed Exercise 7.68 omits the sign. The element −1 is a unit.
theorem exercise_7_6_23_isUnit_iff_pow_two (x : ℚ) (hx : x ∈ zHalf) :
    IsUnit (⟨x, hx⟩ : zHalf) ↔ ∃ i : ℤ, x = (2 : ℚ) ^ i ∨ x = -((2 : ℚ) ^ i) :=
  sorry

/-- Exercise 7.6.23 (3): every non-zero ideal `I` of `ℤ[1/2]` is principal, `I = (m)`, and the
generator is a uniquely determined odd integer `m` (viewed in `ℤ[1/2]` via
`algebraMap ℤ zHalf`). -/
-- Positive normalization makes the odd generator unique, since (m) = (−m).
theorem exercise_7_6_23_ideal_eq_span_odd (I : Ideal zHalf) (hI : I ≠ ⊥) :
    ∃! m : ℤ, 0 < m ∧ Odd m ∧ I = Ideal.span ({algebraMap ℤ zHalf m} : Set zHalf) :=
  sorry

/-- An element `y` of `ℤ[1/2]` lies in the principal ideal `(m)` exactly when the generator `m`
divides `y`. -/
theorem mem_ideal_span_iff (m y : zHalf) :
    y ∈ Ideal.span ({m} : Set zHalf) ↔ m ∣ y :=
  Ideal.mem_span_singleton

/-- Two principal ideals of `ℤ[1/2]` coincide exactly when their generators are associated, i.e.
differ by multiplication by a unit of `zHalf`; this is the uniqueness-up-to-units content behind
the odd generator in clause (3). -/
theorem ideal_eq_iff_associated (m n : zHalf) :
    Ideal.span ({m} : Set zHalf) = Ideal.span ({n} : Set zHalf) ↔ Associated m n :=
  Ideal.span_singleton_eq_span_singleton

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.6.23, plus the source-facing declarations.
#check @Localization.subalgebra.ofField
#check @Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField
#check @Submonoid.powers
#check @Submonoid.mem_powers_iff
#check @IsLocalization.Away
#check @IsLocalization.Away.algebraMap_isUnit_iff
#check @Ideal.span
#check @Ideal.mem_span_singleton
#check @Ideal.span_singleton_eq_span_singleton
#check @IsPrincipalIdealRing
#check @Ch7.zHalf
#check @Ch7.exercise_7_6_23_carrier_eq_div_pow_two
#check @Ch7.exercise_7_6_23_isUnit_iff_pow_two
#check @Ch7.exercise_7_6_23_ideal_eq_span_odd
#check @Ch7.mem_ideal_span_iff
#check @Ch7.ideal_eq_iff_associated
