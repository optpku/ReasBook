/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.CompletionIntegerBasics
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

noncomputable section

open IsDedekindDomain Filter
open scoped NumberField Topology WithZero

namespace NumberField.Ramification

variable {L : Type*} [Field L] [NumberField L] (q : HeightOneSpectrum (𝓞 L))

/-- Every residue of a local integer has a representative in the global number ring. -/
theorem finite_adicCompletion_residueField :
    Finite (IsLocalRing.ResidueField (q.adicCompletionIntegers L)) := by
  let E := q.adicCompletion L
  let O := q.adicCompletionIntegers L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  let f := algebraMap (𝓞 L) O
  let m := IsLocalRing.maximalIdeal O
  have hf (r : 𝓞 L) : ((f r : O) : E) = algebraMap (𝓞 L) E r := rfl
  have hker : q.asIdeal ≤ Ideal.comap f m := by
    intro r hr
    apply (Valuation.mem_maximalIdeal_iff E V).2
    change V ((f r : O) : E) < 1
    rw [hf, completionIntegerValuation q]
    exact (q.intValuation_lt_one_iff_mem _).mpr hr
  let g : (𝓞 L ⧸ q.asIdeal) →+* (O ⧸ m) := Ideal.quotientMap m f hker
  haveI : Finite (𝓞 L ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
  apply Finite.of_surjective g
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : (x : E) ∈ closure (Set.range (algebraMap (𝓞 L) E)) := by
    rw [← adicCompletionIntegers_eq_closure_globalIntegers q]
    exact x.property
  let B := {z : E | V.restrict (z - (x : E)) < 1}
  have hB : B ∈ 𝓝 (x : E) := Valued.mem_nhds.mpr ⟨1, Set.Subset.rfl⟩
  obtain ⟨_, hb, r, rfl⟩ := mem_closure_iff_nhds.mp hx B hB
  refine ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.eq.mpr ?_⟩
  apply (Valuation.mem_maximalIdeal_iff E V).mpr
  change V ((f r : O) - x : E) < 1
  rw [hf]
  change V.restrict (algebraMap (𝓞 L) E r - (x : E)) < 1 at hb
  rw [← map_one V.restrict] at hb
  simpa only [map_one] using V.restrict_lt_iff.mp hb

/-- The canonical adic topology and value comparisons make the completion a local field. -/
theorem adicCompletion_isNonarchimedeanLocalField_of_compatible
    [ValuativeRel (q.adicCompletion L)] [(Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰).Compatible] :
    IsNonarchimedeanLocalField (q.adicCompletion L) := by
  let E := q.adicCompletion L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  haveI : IsValuativeTopology E := IsValuativeTopology.of_mem_nhds_iff_vle V Valued.mem_nhds
  haveI : ValuativeRel.IsNontrivial E := (ValuativeRel.isNontrivial_iff_isNontrivial V).mpr inferInstance
  have hc : CompactSpace (q.adicCompletionIntegers L) :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := E) (Γ₀ := ℤᵐ⁰)).mpr ⟨(Valued.isClosed_valuationSubring E).isComplete.completeSpace_coe,
        inferInstanceAs (IsDiscreteValuationRing (q.adicCompletionIntegers L)), finite_adicCompletion_residueField q⟩
  have hc' : IsCompact (q.adicCompletionIntegers L : Set E) := isCompact_iff_compactSpace.mpr hc
  haveI : LocallyCompactSpace E := IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup hc'
    ((Valued.isOpen_valuationSubring E).mem_nhds (q.adicCompletionIntegers L).zero_mem)
  exact { }

/-- The prime-adic valuative relation is the canonical compatible presentation. -/
theorem adicCompletion_isNonarchimedeanLocalField :
    letI : ValuativeRel (q.adicCompletion L) := ValuativeRel.ofValuation
      (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰)
    IsNonarchimedeanLocalField (q.adicCompletion L) := by
  let E := q.adicCompletion L
  let V : Valuation E ℤᵐ⁰ := Valued.v
  letI : ValuativeRel E := ValuativeRel.ofValuation V
  letI : V.Compatible := Valuation.Compatible.ofValuation V
  exact adicCompletion_isNonarchimedeanLocalField_of_compatible q

end NumberField.Ramification
