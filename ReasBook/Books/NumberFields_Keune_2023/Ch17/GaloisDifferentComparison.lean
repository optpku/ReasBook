/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.GaloisDifferentTraceCriterion
public import NumberFields_Keune_2023.Ch17.Corollary_17_78_GlobalDifferent
public import NumberFields_Keune_2023.Ch17.Theorem_17_77

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped WithZero NumberField nonZeroDivisors

namespace NumberField.Ramification

/-- A power bounds the different precisely when every member of its inverse
has integral trace. This is the fractional-ideal criterion in element form. -/
theorem different_le_prime_power_iff_integral_traces
    {A B F E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDedekindDomain B] [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra B E] [IsFractionRing B E] [Algebra A B] [Algebra F E] [Algebra A E]
    [IsScalarTower A F E] [IsScalarTower A B E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsIntegralClosure B A E] [Module.IsTorsionFree A B] (P : Ideal B) (hP : P ≠ ⊥) (n : ℕ) :
    differentIdeal A B ≤ P ^ n ↔ ∀ x : E, x ∈ ((P ^ n : Ideal B) : FractionalIdeal B⁰ E)⁻¹ →
      Algebra.trace F E x ∈ (algebraMap A F).range := by
  rw [differentialIdeal_le_iff (K := F) (L := E) (pow_ne_zero n hP), Submodule.one_eq_range]
  exact ⟨fun h x hx ↦ h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, he⟩ ↦ he ▸ h x hx⟩

private theorem le_count_iff_le_power {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P I : Ideal B) (hP : Prime P) (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ (Associates.mk P).count (Associates.mk I).factors ↔ I ≤ P ^ n := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI)
    (Associates.irreducible_mk.mpr hP.irreducible), ← Associates.mk_pow,
    Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

private theorem integerRing_trace_test_congr {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A A' : ValuationSubring F} {B B' : ValuationSubring E} (hA : A = A') (hB : B = B') (n : ℕ) :
    (∀ x : E, x ∈ ((IsLocalRing.maximalIdeal B ^ n : Ideal B) : FractionalIdeal B⁰ E)⁻¹ →
      Algebra.trace F E x ∈ A) ↔
    (∀ x : E, x ∈ ((IsLocalRing.maximalIdeal B' ^ n : Ideal B') : FractionalIdeal B'⁰ E)⁻¹ →
      Algebra.trace F E x ∈ A') := by
  subst A'
  subst B'
  rfl

/-- For a Galois extension of number fields the global different exponent
equals the local one at the canonical valuations of the chosen primes. -/
theorem globalDifferentExponent_eq_localDifferentExponent_of_compatible
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    [ValuativeRel (p.adicCompletion K)] [ValuativeRel (q.adicCompletion L)]
    [(Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).Compatible]
    [(Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰).Compatible]
    [IsNonarchimedeanLocalField (p.adicCompletion K)] [IsNonarchimedeanLocalField (q.adicCompletion L)]
    [(ValuativeRel.valuation (p.adicCompletion K)).HasExtension (ValuativeRel.valuation (q.adicCompletion L))]
    [IsDedekindDomain (ValuativeRel.valuation (q.adicCompletion L)).valuationSubring] :
    globalDifferentExponent (K := K) q.asIdeal = differentExponent (p.adicCompletion K) (q.adicCompletion L) := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let A := (ValuativeRel.valuation F).valuationSubring
  let B := (ValuativeRel.valuation E).valuationSubring
  let P := IsLocalRing.maximalIdeal B
  letI := NumberField.HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField F ℤᵐ⁰
  letI := NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image
    (K := K) (E := F) (q.denseRange_algebraMap L)
  letI : IsIntegralClosure B A E := NumberFieldText.Ch17.isIntegralClosure_local_integer F E
  letI : Module.Finite A B := NumberField.LocalField.moduleFinite_canonical_integer (F := F) (E := E)
  letI : IsFractionRing B E := inferInstanceAs (IsFractionRing (ValuativeRel.valuation E).integer E)
  letI : IsFractionRing A F := inferInstanceAs (IsFractionRing (ValuativeRel.valuation F).integer F)
  letI : IsIntegrallyClosed A := inferInstanceAs (IsIntegrallyClosed (ValuativeRel.valuation F).integer)
  have hA : A = p.adicCompletionIntegers K :=
    (Valuation.isEquiv_iff_valuationSubring _ Valued.v).mp (ValuativeRel.isEquiv _ _)
  have hB : B = q.adicCompletionIntegers L :=
    (Valuation.isEquiv_iff_valuationSubring _ Valued.v).mp (ValuativeRel.isEquiv _ _)
  have hP : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField
    (IsLocalRing.maximalIdeal.isMaximal B) (by rw [hB]; exact IsDiscreteValuationRing.not_isField _)
  have hD : differentIdeal A B ≠ ⊥ := by
    rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := E), coeIdeal_differentIdeal A F E B]
    simp
  change (Associates.mk q.asIdeal).count (Associates.mk (differentIdeal (𝓞 K) (𝓞 L))).factors =
    (Associates.mk P).count (Associates.mk (differentIdeal A B)).factors
  apply Nat.le_antisymm <;> apply le_of_forall_le <;> intro n hn
  all_goals
    have hglobal := (le_count_iff_le_power q.asIdeal _ (Ideal.prime_of_isPrime q.ne_bot q.isPrime)
      (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L)) n).trans
      (different_le_prime_power_iff_integral_traces (F := K) (E := L) q.asIdeal q.ne_bot n)
    have hlocal := (le_count_iff_le_power P _ (Ideal.prime_of_isPrime hP (IsLocalRing.maximalIdeal.isMaximal B).isPrime)
      hD n).trans (different_le_prime_power_iff_integral_traces (F := F) (E := E) P hP n)
    have hx (x : F) : x ∈ (algebraMap A F).range ↔ x ∈ A := by
      exact ⟨fun ⟨a, h⟩ ↦ h ▸ a.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
    simp only [hx] at hlocal
    have hiff := hglobal.trans ((global_trace_test_iff_completed_trace_test p q n).trans
      ((integerRing_trace_test_congr hA hB n).symm.trans hlocal.symm))
    first | exact hiff.mp hn | exact hiff.mpr hn

end NumberField.Ramification
