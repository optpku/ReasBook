/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_2_1

/-!
# Theorem 7.2.2 (source Theorem 7.4): associates and unique multipliers

Shoup, §7.1.2:

> Let `R` be a ring. (i) Suppose `a`, `b ∈ R`, and that either `a` or `b` is not a zero divisor.
> Then `a ∣ b` and `b ∣ a` if and only if `a * r = b` for some unit `r ∈ R*`. (ii) Suppose
> `a`, `b ∈ R`, `a ∣ b`, `a ≠ 0`, and `a` is not a zero divisor. Then there exists a unique `r ∈ R`
> such that `a * r = b`, denoted `b / a`.

Units `R*` are mathlib's `IsUnit`, and the unit-witness form is exactly mathlib's
`Associated a b` (`∃ u : Rˣ, a * u = b`); the source-facing clauses are stated over the project
predicate `Ch7.IsZeroDivisor`. No new primitive owner is introduced. All bodies are `:= sorry`:
this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- **Theorem 7.2.2 (1)**. Let `R` be a ring and `a`, `b ∈ R`, with `a` or `b` not a zero divisor.
Then `a ∣ b` and `b ∣ a` if and only if `a * r = b` for some unit `r ∈ R*`. -/
theorem thm_7_2_2_dvd_dvd_iff_unit_mul {R : Type u} [CommRing R] (a b : R)
    (h : ¬ IsZeroDivisor a ∨ ¬ IsZeroDivisor b) :
    (a ∣ b ∧ b ∣ a) ↔ ∃ r : R, IsUnit r ∧ a * r = b :=
  by
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      by_cases ha : a = 0
      · exact ⟨1, isUnit_one, by simpa only [ha, zero_mul] using hr.symm⟩
      have hb : b ≠ 0 := by
        intro hb
        exact ha (by simpa only [hb, zero_mul] using hs)
      have hprod : r * s = 1 := by
        rcases h with h | h
        · apply thm_7_2_1_cancel_of_not_isZeroDivisor a _ _ ha h
          rw [← mul_assoc, ← hr, ← hs, mul_one]
        · have hs' : s * r = 1 := by
            apply thm_7_2_1_cancel_of_not_isZeroDivisor b _ _ hb h
            rw [← mul_assoc, ← hs, ← hr, mul_one]
          simpa only [mul_comm] using hs'
      exact ⟨r, ⟨⟨r, s, hprod, by simpa only [mul_comm] using hprod⟩, rfl⟩, hr.symm⟩
    · rintro ⟨r, ⟨u, rfl⟩, heq⟩
      exact (show Associated a b from ⟨u, heq⟩).dvd_dvd

/-- **Theorem 7.2.2 (2)**. Let `R` be a ring, `a`, `b ∈ R` with `a ∣ b`, `a ≠ 0`, and `a` not a
zero divisor. Then there is a unique `r ∈ R` with `a * r = b`. The source denotes this `r` by
`b / a`; only the existence and uniqueness of the multiplier is asserted. -/
theorem thm_7_2_2_exists_unique_mul_of_dvd {R : Type u} [Ring R] (a b : R) (hab : a ∣ b)
    (ha0 : a ≠ 0) (ha : ¬ IsZeroDivisor a) : ∃! r : R, a * r = b :=
  by
    obtain ⟨r, hr⟩ := hab
    exact ⟨r, hr.symm, fun t ht => thm_7_2_1_cancel_of_not_isZeroDivisor a t r ha0 ha (ht.trans hr)⟩

/-- Companion to Theorem 7.2.2 (1) in the canonical-owner vocabulary: the "not a zero divisor"
condition is carried by membership in mathlib's submonoid `nonZeroDivisors R`. -/
theorem thm_7_2_2_dvd_dvd_iff_unit_mul_nonZeroDivisors {R : Type u} [CommRing R] (a b : R)
    (h : a ∈ nonZeroDivisors R ∨ b ∈ nonZeroDivisors R) :
    (a ∣ b ∧ b ∣ a) ↔ ∃ r : R, IsUnit r ∧ a * r = b :=
  by
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      have hrs : r * s = 1 := by
        apply sub_eq_zero.mp
        rcases h with ha | hb
        · apply (mem_nonZeroDivisors_iff.mp ha).1 (r * s - 1)
          have hz : a * (r * s - 1) = 0 := by
            rw [mul_sub, mul_one, ← mul_assoc, ← hr, ← hs, sub_self]
          simpa only [mul_comm] using hz
        · apply (mem_nonZeroDivisors_iff.mp hb).1 (r * s - 1)
          have hz : b * (r * s - 1) = 0 := by
            rw [mul_comm r s, mul_sub, mul_one, ← mul_assoc, ← hs, ← hr, sub_self]
          simpa only [mul_comm] using hz
      exact ⟨r, ⟨⟨r, s, hrs, (mul_comm s r).trans hrs⟩, rfl⟩, hr.symm⟩
    · rintro ⟨r, ⟨u, rfl⟩, hu⟩
      refine ⟨⟨↑u, hu.symm⟩, ⟨(↑(u⁻¹) : R), ?_⟩⟩
      rw [← hu, mul_assoc]
      simp

/-- The unit-witness presentation of Theorem 7.2.2 (1) is exactly mathlib's `Associated`:
`a ~ᵤ b` iff `a * r = b` for some unit `r`. -/
theorem thm_7_2_2_associated_iff_unit_mul {R : Type u} [Ring R] (a b : R) :
    Associated a b ↔ ∃ r : R, IsUnit r ∧ a * r = b :=
  by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, u.isUnit, hu⟩
    · rintro ⟨r, ⟨u, rfl⟩, hu⟩
      exact ⟨u, hu⟩

/-- Corollary of Theorem 7.2.2 (1) over an integral domain, where the zero-divisor hypothesis is
vacuous; the owner is `dvd_dvd_iff_associated`. -/
theorem thm_7_2_2_dvd_dvd_iff_associated_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (a b : R) : (a ∣ b ∧ b ∣ a) ↔ Associated a b :=
  dvd_dvd_iff_associated

/-- Companion to Theorem 7.2.2 (2) in the canonical-owner vocabulary: the "not a zero divisor"
condition is carried by `a ∈ nonZeroDivisors R`. -/
theorem thm_7_2_2_exists_unique_mul_of_dvd_nonZeroDivisors {R : Type u} [Ring R] (a b : R)
    (hab : a ∣ b) (ha0 : a ≠ 0) (ha : a ∈ nonZeroDivisors R) : ∃! r : R, a * r = b :=
  by
    obtain ⟨r, hr⟩ := hab
    exact ⟨r, hr.symm, fun t ht => (mul_cancel_left_mem_nonZeroDivisors ha).mp (ht.trans hr)⟩

/-- Spec companion for `b / a` in Theorem 7.2.2 (2): the unique multiplier `r` exists, satisfies
`a * r = b`, and is characterized among solutions of that equation. -/
theorem thm_7_2_2_right_mul_spec {R : Type u} [Ring R] (a b : R) (hab : a ∣ b) (ha0 : a ≠ 0)
    (ha : ¬ IsZeroDivisor a) : ∃ r : R, a * r = b ∧ ∀ s : R, a * s = b → s = r :=
  by
    obtain ⟨r, hr, hu⟩ := thm_7_2_2_exists_unique_mul_of_dvd a b hab ha0 ha
    exact ⟨r, hr, hu⟩

end Ch7

end

-- Canonical mathlib owners reused by Theorem 7.2.2, plus the source-facing bridge declarations.
#check @Associated
#check @associated_of_dvd_dvd
#check @dvd_dvd_iff_associated
#check @IsUnit.exists_right_inv
#check @IsUnit.exists_left_inv
#check @mul_left_cancel₀
#check @Ch7.IsZeroDivisor
#check @Ch7.definition_7_2_1_isZeroDivisor_iff
#check @Ch7.thm_7_2_1_cancel_of_not_isZeroDivisor
#check @Ch7.thm_7_2_2_dvd_dvd_iff_unit_mul
#check @Ch7.thm_7_2_2_exists_unique_mul_of_dvd
