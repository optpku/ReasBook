/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Theorem_10_112
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped WithZero NumberField Pointwise nonZeroDivisors BigOperators

namespace NumberField.Ramification

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

omit [NumberField K] in
/-- An element of the inverse of a prime power can have a pole only at that
prime. Its conjugates can have a pole only at the corresponding conjugate prime. -/
theorem conjugate_inverse_prime_pow_integral_away
    (q w : HeightOneSpectrum (𝓞 L)) (n : ℕ) (σ : L ≃ₐ[K] L)
    (hne : σ • q.asIdeal ≠ w.asIdeal) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    w.valuation L (σ z) ≤ 1 := by
  have hsep : ∃ a ∈ q.asIdeal, σ • a ∉ w.asIdeal := by
    by_contra! h
    apply hne
    have hle : q.asIdeal ≤ σ⁻¹ • w.asIdeal := fun a ha ↦
      Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa only [inv_inv] using h a ha)
    have hproper : σ⁻¹ • w.asIdeal ≠ ⊤ := fun he ↦ w.isMaximal.ne_top
      (by simpa [show σ • (⊤ : Ideal (𝓞 L)) = ⊤ from Ideal.map_top _] using congrArg (fun J : Ideal (𝓞 L) ↦ σ • J) he)
    have he := congrArg (fun J : Ideal (𝓞 L) ↦ σ • J) (q.isMaximal.eq_of_le hproper hle)
    simpa using he
  obtain ⟨a, ha, haw⟩ := hsep
  have hI : ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    simpa using pow_ne_zero n q.ne_bot
  have hz' := (FractionalIdeal.mem_inv_iff hI).mp hz (algebraMap (𝓞 L) L (a ^ n))
    (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.pow_mem_pow ha n))
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp hz'
  have hab : σ z * (algebraMap (𝓞 L) L (σ • a)) ^ n = algebraMap (𝓞 L) L (σ • b) := by
    have hcoe (d : 𝓞 L) : algebraMap (𝓞 L) L (σ • d) = σ (algebraMap (𝓞 L) L d) := rfl
    simpa only [map_mul, map_pow, hcoe] using (congrArg σ hb.symm)
  have hv : w.valuation L (algebraMap (𝓞 L) L (σ • b)) ≤ 1 := w.valuation_le_one (σ • b)
  rw [← hab, map_mul, map_pow, (w.valuation_eq_one_iff_notMem.mpr haw), one_pow, mul_one] at hv
  exact hv

omit [NumberField K] in
/-- Modulo the local integers, the full Galois trace of an element of the
inverse prime power is its sum over the decomposition group. -/
theorem valuation_trace_sub_decomposition_sum_le_one [FiniteDimensional K L] [IsGalois K L]
    (q : HeightOneSpectrum (𝓞 L)) (n : ℕ) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    q.valuation L (algebraMap K L (Algebra.trace K L z) -
      ∑ σ : MulAction.stabilizer (L ≃ₐ[K] L) q.asIdeal, σ.1 z) ≤ 1 := by
  classical
  let D := MulAction.stabilizer (L ≃ₐ[K] L) q.asIdeal
  have he : (∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ ∈ D), σ z) =
      ∑ σ : D, σ.1 z := by
    exact Finset.sum_subtype _ (by simp) _
  rw [trace_eq_sum_automorphisms, ← he,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : L ≃ₐ[K] L ↦ σ ∈ D) (fun σ ↦ σ z),
    add_sub_cancel_left]
  apply (q.valuation L).valuationSubring.sum_mem
  intro σ hσ
  apply conjugate_inverse_prime_pow_integral_away q q n σ _ hz
  exact fun h ↦ (Finset.mem_filter.mp hσ).2 (MulAction.mem_stabilizer_iff.mpr h)

/-- For a global number, the local trace at a chosen prime is the sum of its
conjugates in the decomposition group, embedded in the completed field. -/
theorem localTrace_eq_decomposition_sum
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (z : L) :
    algebraMap (p.adicCompletion K) (q.adicCompletion L)
      (Algebra.trace (p.adicCompletion K) (q.adicCompletion L) (algebraMap L _ z)) =
    algebraMap L (q.adicCompletion L) (∑ σ : MulAction.stabilizer (L ≃ₐ[K] L) q.asIdeal, σ.1 z) := by
  letI := NumberField.HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  letI := NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image
    (K := K) (E := p.adicCompletion K) (q.denseRange_algebraMap L)
  obtain ⟨e, he⟩ := NumberField.HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  rw [trace_eq_sum_automorphisms, map_sum]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun σ ↦ (he σ z).symm)

/-- The global trace and the local trace at the unique possible pole agree
modulo the canonical local integer ring. -/
theorem trace_sub_localTrace_mem_adicCompletionIntegers
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (n : ℕ) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    algebraMap L (q.adicCompletion L) (algebraMap K L (Algebra.trace K L z)) -
      algebraMap (p.adicCompletion K) (q.adicCompletion L)
        (Algebra.trace (p.adicCompletion K) (q.adicCompletion L) (algebraMap L _ z)) ∈
        q.adicCompletionIntegers L := by
  rw [localTrace_eq_decomposition_sum p q, ← map_sub]
  change Valued.v (algebraMap L (q.adicCompletion L) _) ≤ 1
  have hv (x : L) : Valued.v (algebraMap L (q.adicCompletion L) x) = q.valuation L x :=
    q.valuedAdicCompletion_eq_valuation' x
  rw [hv]
  exact valuation_trace_sub_decomposition_sum_le_one q n hz

end NumberField.Ramification
