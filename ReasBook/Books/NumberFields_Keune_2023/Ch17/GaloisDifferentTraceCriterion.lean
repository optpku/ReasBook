/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.GaloisDifferentTraceIntegrality
public import NumberFields_Keune_2023.Ch17.InversePrimePowerApproximation
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped WithZero NumberField nonZeroDivisors Topology

namespace NumberField.Ramification

/-- The completed extension pulls its canonical valuation ring back to the
canonical valuation ring at the base prime. -/
theorem algebraMap_mem_adicCompletionIntegers_iff
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (x : p.adicCompletion K) :
    algebraMap (p.adicCompletion K) (q.adicCompletion L) x ∈ q.adicCompletionIntegers L ↔
      x ∈ p.adicCompletionIntegers K := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let f := algebraMap F E
  let U : Set F := f ⁻¹' (q.adicCompletionIntegers L : Set E)
  let V : Set F := p.adicCompletionIntegers K
  have hU : IsClopen U := (Valued.isClopen_valuationSubring E).preimage (continuous_algebraMap F E)
  have hV : IsClopen V := Valued.isClopen_valuationSubring F
  have heq : {y : F | y ∈ U ↔ y ∈ V} = (U ∩ V) ∪ (Uᶜ ∩ Vᶜ) := by
    ext y
    change (y ∈ U ↔ y ∈ V) ↔ (y ∈ U ∧ y ∈ V) ∨ (y ∉ U ∧ y ∉ V)
    tauto
  apply (p.denseRange_algebraMap K).induction_on x (p := fun y ↦ y ∈ U ↔ y ∈ V)
  · rw [heq]
    exact (hU.1.inter hV.1).union (hU.2.isClosed_compl.inter hV.2.isClosed_compl)
  · intro y
    change Valued.v (algebraMap F E (algebraMap K F y)) ≤ (1 : ℤᵐ⁰) ↔
      Valued.v (algebraMap K F y) ≤ (1 : ℤᵐ⁰)
    rw [← IsScalarTower.algebraMap_apply K F E, IsScalarTower.algebraMap_apply K L E,
      show Valued.v (algebraMap L E (algebraMap K L y)) = q.valuation L (algebraMap K L y) from
        q.valuedAdicCompletion_eq_valuation' _, show Valued.v (algebraMap K F y) = p.valuation K y from
        p.valuedAdicCompletion_eq_valuation' y, ← p.valuation_liesOver L q y]
    exact pow_le_one_iff_of_nonneg zero_le (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ p.ne_bot)

/-- Every globally allowed pole remains an allowed pole after completion. -/
theorem algebraMap_mem_inversePrimePower {L : Type*} [Field L] [NumberField L]
    (q : HeightOneSpectrum (𝓞 L)) (n : ℕ) {z : L}
    (hz : z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) :
    algebraMap L (q.adicCompletion L) z ∈
      ((IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n : Ideal (q.adicCompletionIntegers L)) :
      FractionalIdeal (q.adicCompletionIntegers L)⁰ (q.adicCompletion L))⁻¹ := by
  let A := 𝓞 L
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let f := algebraMap L E
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq' rfl
  let I := ((q.asIdeal ^ n : Ideal A) : FractionalIdeal A⁰ L)⁻¹
  have hf : IsFractionRing.map (K := L) (L := E) (FaithfulSMul.algebraMap_injective A O) = f := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    exact (IsLocalization.map_eq _ _).trans <|
      (IsScalarTower.algebraMap_apply A O E x).symm.trans (IsScalarTower.algebraMap_apply A L E x)
  have h : f z ∈ FractionalIdeal.extendedHom E O I := by
    change f z ∈ Submodule.span O (IsFractionRing.map (K := L) (L := E)
      (FaithfulSMul.algebraMap_injective A O) '' (I : Set L))
    rw [hf]
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  dsimp only [I] at h
  rw [map_inv₀, FractionalIdeal.extendedHom_coeIdeal_eq_map, Ideal.map_pow,
    map_prime_eq_completion_maximalIdeal] at h
  exact h

/-- Full equivalence of the trace-integrality tests defining the two
different exponents, for each nonnegative power of the prime. -/
theorem global_trace_test_iff_completed_trace_test
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (n : ℕ) :
    (∀ z : L, z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ →
      Algebra.trace K L z ∈ (algebraMap (𝓞 K) K).range) ↔
    (∀ x : q.adicCompletion L, x ∈
      ((IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n : Ideal (q.adicCompletionIntegers L)) :
      FractionalIdeal (q.adicCompletionIntegers L)⁰ (q.adicCompletion L))⁻¹ →
      Algebra.trace (p.adicCompletion K) (q.adicCompletion L) x ∈ p.adicCompletionIntegers K) := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  letI := NumberField.HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField F ℤᵐ⁰
  letI := NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image
    (K := K) (E := F) (q.denseRange_algebraMap L)
  have ht : Continuous (Algebra.trace F E) := (Algebra.trace F E).continuous_of_finiteDimensional
  constructor
  · intro h x hx
    apply closure_minimal (t := {y : E | Algebra.trace F E y ∈ p.adicCompletionIntegers K}) _
      ((Valued.isClosed_valuationSubring F).preimage ht) (inversePrimePower_subset_closure q n hx)
    rintro _ ⟨z, hz, rfl⟩
    exact (algebraMap_mem_adicCompletionIntegers_iff p q _).mp <|
      (trace_integral_iff_localTrace_integral p q n hz).mp (h z hz)
  · intro h z hz
    exact (trace_integral_iff_localTrace_integral p q n hz).mpr <|
      (algebraMap_mem_adicCompletionIntegers_iff p q _).mpr
        (h _ (algebraMap_mem_inversePrimePower q n hz))

end NumberField.Ramification
