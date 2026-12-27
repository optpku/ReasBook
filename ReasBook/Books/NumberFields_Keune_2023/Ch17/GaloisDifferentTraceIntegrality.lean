/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.GaloisDifferentTrace

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped Pointwise NumberField nonZeroDivisors

namespace NumberField.Ramification

/-- An automorphism takes elements integral at a prime to elements integral at
the conjugate prime. The denominator can be chosen outside the original prime. -/
theorem valuation_conjugate_le_one {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
    (q w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) (hw : σ • q.asIdeal = w.asIdeal)
    {x : L} (hx : q.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  obtain ⟨a, b, hab⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
  have hb : σ • (b : 𝓞 L) ∉ w.asIdeal := by
    rw [← hw, Ideal.smul_mem_pointwise_smul_iff]
    exact b.property
  have hcoe (d : 𝓞 L) : algebraMap (𝓞 L) L (σ • d) = σ (algebraMap (𝓞 L) L d) := rfl
  have hab' : σ x * algebraMap (𝓞 L) L (σ • (b : 𝓞 L)) = algebraMap (𝓞 L) L (σ • a) := by
    simpa only [hcoe, map_mul] using congrArg σ hab
  have hv : w.valuation L (algebraMap (𝓞 L) L (σ • a)) ≤ 1 := w.valuation_le_one _
  rwa [← hab', map_mul, w.valuation_eq_one_iff_notMem.mpr hb, mul_one] at hv

/-- For an element with possible denominator supported only at q, its global
trace is integral precisely when its image at q is integral. -/
theorem trace_integral_iff_at_unique_possible_pole
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (q : HeightOneSpectrum (𝓞 L)) (n : ℕ) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    Algebra.trace K L z ∈ (algebraMap (𝓞 K) K).range ↔
      q.valuation L (algebraMap K L (Algebra.trace K L z)) ≤ 1 := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
      IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
    exact q.valuation_le_one _
  · intro h
    have hall (w : HeightOneSpectrum (𝓞 L)) :
        w.valuation L (algebraMap K L (Algebra.trace K L z)) ≤ 1 := by
      by_cases hw : ∃ σ : L ≃ₐ[K] L, σ • q.asIdeal = w.asIdeal
      · obtain ⟨σ, hσ⟩ := hw
        simpa only [AlgEquiv.commutes] using valuation_conjugate_le_one q w σ hσ h
      · rw [trace_eq_sum_automorphisms]
        exact (w.valuation L).valuationSubring.sum_mem fun σ _ ↦
          conjugate_inverse_prime_pow_integral_away q w n σ (fun he ↦ hw ⟨σ, he⟩) hz
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L _ hall
    have hInt : IsIntegral ℤ (algebraMap K L (Algebra.trace K L z)) := by
      rw [← hb]
      exact b.isIntegral_coe
    refine ⟨⟨Algebra.trace K L z, ?_⟩, rfl⟩
    exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp hInt

/-- The global trace on an inverse prime power is integral exactly when the
corresponding local trace, embedded in the completed extension, is integral. -/
theorem trace_integral_iff_localTrace_integral
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (n : ℕ) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    Algebra.trace K L z ∈ (algebraMap (𝓞 K) K).range ↔
      algebraMap (p.adicCompletion K) (q.adicCompletion L)
        (Algebra.trace (p.adicCompletion K) (q.adicCompletion L) (algebraMap L _ z)) ∈
        q.adicCompletionIntegers L := by
  rw [trace_integral_iff_at_unique_possible_pole q n hz]
  have hv (y : L) : algebraMap L (q.adicCompletion L) y ∈ q.adicCompletionIntegers L ↔
      q.valuation L y ≤ 1 := by
    change Valued.v (algebraMap L (q.adicCompletion L) y) ≤ (1 : WithZero (Multiplicative ℤ)) ↔ _
    rw [show Valued.v (algebraMap L (q.adicCompletion L) y) = q.valuation L y from
      q.valuedAdicCompletion_eq_valuation' y]
  rw [← hv]
  have hd := trace_sub_localTrace_mem_adicCompletionIntegers p q n hz
  constructor
  · intro h
    have h' := (q.adicCompletionIntegers L).toSubring.sub_mem h hd
    rw [sub_sub_cancel] at h'
    exact h'
  · intro h
    have h' := (q.adicCompletionIntegers L).toSubring.add_mem hd h
    rw [sub_add_cancel] at h'
    exact h'

end NumberField.Ramification
