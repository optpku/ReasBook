/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.CompletionIntegerBasics
public import Mathlib.RingTheory.FractionalIdeal.Extended

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero Topology

namespace NumberField.Ramification

/-- Extending a fractional ideal to the completed integer ring produces
elements that can be approximated by its original global elements. -/
theorem extendedFractionalIdeal_subset_closure
    {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L))
    (I : FractionalIdeal (𝓞 L)⁰ L) :
    ((FractionalIdeal.extendedHom (q.adicCompletion L) (q.adicCompletionIntegers L) I :
      FractionalIdeal (q.adicCompletionIntegers L)⁰ (q.adicCompletion L)) : Set (q.adicCompletion L)) ⊆
      closure (algebraMap L (q.adicCompletion L) '' (I : Set L)) := by
  let A := 𝓞 L
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq' rfl
  let f := algebraMap L E
  let M := (I : Submodule A L).map (IsScalarTower.toAlgHom A L E).toLinearMap
  have hM : (M : Set E) = f '' (I : Set L) := rfl
  letI : ContinuousConstSMul A E := ⟨fun a ↦ by
    simp only [Algebra.smul_def]
    exact continuous_const_mul _⟩
  let C := M.topologicalClosure
  have hmul (r : O) {x : E} (hx : x ∈ C) : (r : E) * x ∈ C := by
    have hr := r.property
    change (r : E) ∈ (q.adicCompletionIntegers L : Set E) at hr
    rw [adicCompletionIntegers_eq_closure_globalIntegers q] at hr
    apply closure_minimal (t := {y : E | y * x ∈ C}) _
      (M.isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)) hr
    rintro _ ⟨a, rfl⟩
    change algebraMap A E a * x ∈ C
    rw [← Algebra.smul_def]
    exact C.smul_mem a hx
  have hf : IsFractionRing.map (K := L) (L := E) (FaithfulSMul.algebraMap_injective A O) = f := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro x
    rw [show (IsFractionRing.map (K := L) (L := E) (FaithfulSMul.algebraMap_injective A O)) (algebraMap A L x) = algebraMap O E (algebraMap A O x) from IsLocalization.map_eq _ _]
    exact (IsScalarTower.algebraMap_apply A O E x).symm.trans (IsScalarTower.algebraMap_apply A L E x)
  intro x hx
  change x ∈ Submodule.span O (IsFractionRing.map (K := L) (L := E)
    (FaithfulSMul.algebraMap_injective A O) '' (I : Set L)) at hx
  rw [hf] at hx
  rw [← hM]
  change x ∈ C
  induction hx using Submodule.span_induction with
  | mem y hy => exact M.le_topologicalClosure (show y ∈ (M : Set E) by rw [hM]; exact hy)
  | zero => exact C.zero_mem
  | add x y _ _ hx hy => exact C.add_mem hx hy
  | smul r x _ hx => exact hmul r hx

/-- Extending a prime ideal to the integers of its adic completion gives
the maximal ideal. A global uniformizer generates the latter locally. -/
theorem map_prime_eq_completion_maximalIdeal
    {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L)) :
    q.asIdeal.map (algebraMap (𝓞 L) (q.adicCompletionIntegers L)) =
      IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) := by
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let f := algebraMap (𝓞 L) O
  have hv (a : 𝓞 L) : Valued.v ((f a : O) : E) = q.intValuation a := by
    rw [show ((f a : O) : E) = algebraMap L E (algebraMap (𝓞 L) L a) from
      (IsScalarTower.algebraMap_apply (𝓞 L) L E a)]
    exact (q.valuedAdicCompletion_eq_valuation' _).trans (q.valuation_of_algebraMap _)
  have hmem (y : O) : y ∈ IsLocalRing.maximalIdeal O ↔ Valued.v (y : E) ≤ WithZero.exp (-1 : ℤ) := by
    simpa only [pow_one, Nat.cast_one] using mem_completionMaximalIdeal_pow_iff q 1 y
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    apply (hmem (f a)).mpr
    rw [hv]
    simpa only [Nat.cast_one, pow_one] using (q.intValuation_le_pow_iff_mem a 1).mpr (by simpa using ha)
  · obtain ⟨t, ht⟩ := q.intValuation_exists_uniformizer
    have htq : t ∈ q.asIdeal := by
      simpa only [pow_one] using (q.intValuation_le_pow_iff_mem t 1).mp (by simp [ht])
    have ht' : Valued.v ((f t : O) : E) = WithZero.exp (-1 : ℤ) := (hv t).trans ht
    intro y hy
    have hdiv : f t ∣ y := (HeightOneSpectrum.adicCompletionIntegers.integers L q).dvd_iff_le.mpr
      (show Valued.v (y : E) ≤ Valued.v ((f t : O) : E) by rw [ht']; exact (hmem y).mp hy)
    exact (q.asIdeal.map f).mem_of_dvd hdiv (Ideal.mem_map_of_mem f htq)

/-- The inverse of any global prime power approximates every member of the
corresponding local inverse prime power to arbitrary adic precision. -/
theorem inversePrimePower_subset_closure
    {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L)) (n : ℕ)
    {x : q.adicCompletion L}
    (hx : x ∈ ((IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n : Ideal (q.adicCompletionIntegers L)) :
      FractionalIdeal (q.adicCompletionIntegers L)⁰ (q.adicCompletion L))⁻¹) :
    x ∈ closure (algebraMap L (q.adicCompletion L) ''
      {z : L | z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹}) := by
  have h := extendedFractionalIdeal_subset_closure q
    (((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹)
  rw [map_inv₀, FractionalIdeal.extendedHom_coeIdeal_eq_map, Ideal.map_pow,
    map_prime_eq_completion_maximalIdeal] at h
  exact h hx

/-- Every element of the local inverse prime power has a global representative
in the corresponding global inverse prime power, modulo the local integers. -/
theorem exists_inversePrimePower_sub_mem_integers
    {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L)) (n : ℕ)
    {x : q.adicCompletion L}
    (hx : x ∈ ((IsLocalRing.maximalIdeal (q.adicCompletionIntegers L) ^ n : Ideal (q.adicCompletionIntegers L)) :
      FractionalIdeal (q.adicCompletionIntegers L)⁰ (q.adicCompletion L))⁻¹) :
    ∃ z : L, z ∈ ((q.asIdeal ^ n : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ ∧
      x - algebraMap L (q.adicCompletion L) z ∈ q.adicCompletionIntegers L := by
  let E := q.adicCompletion L
  let U := {y : E | x - y ∈ q.adicCompletionIntegers L}
  have hu : IsOpen U := (Valued.isOpen_valuationSubring E).preimage
    (continuous_const.sub continuous_id : Continuous (fun y : E ↦ x - y))
  have hxu : x ∈ U := by change x - x ∈ q.adicCompletionIntegers L; simp
  obtain ⟨_, ⟨hy, z, hz, rfl⟩⟩ := (mem_closure_iff.mp (inversePrimePower_subset_closure q n hx)) U hu hxu
  exact ⟨z, hz, hy⟩

end NumberField.Ramification
