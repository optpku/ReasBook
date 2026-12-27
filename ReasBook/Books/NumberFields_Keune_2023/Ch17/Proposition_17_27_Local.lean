/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_77
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Automatic
public import NumberFields_Keune_2023.Ch17.Lemma_17_21
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Proposition_17_24_RealIndex
public import NumberFields_Keune_2023.Ch17.Notation_17_23_Quotient

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open _root_.LocalField.NFArtin

lemma restrict_relation {K E : Type u} [Field K] [Field E] [Algebra K E]
    [ValuativeRel K] [ValuativeRel E] (he : (v₀ K).HasExtension (v₀ E)) (x y : K) :
    x ≤ᵥ y ↔ v₀ E (algebraMap K E x) ≤ v₀ E (algebraMap K E y) :=
  (Valuation.Compatible.vle_iff_le (v:=v₀ K) x y).trans (he.val_isEquiv_comap x y)

set_option maxHeartbeats 1500000 in
/-- The intermediate field with its prescribed restricted valuation is itself
a local field. The resulting topology is only used in proving the comparison. -/
lemma intermediate_local (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (M : IntermediateField F E) [vM : ValuativeRel M] [(v₀ M).HasExtension (v₀ E)] :
    ∃ t : TopologicalSpace M, letI := t; IsNonarchimedeanLocalField M := by
  have hr (x y : M) := restrict_relation
    (inferInstance : (v₀ M).HasExtension (v₀ E)) x y
  obtain ⟨w,t,hw,_⟩ := extend F M
  have hs (w' : ValuativeRel M) (t' : TopologicalSpace M)
      (h' : letI := w'; letI := t'; IsNonarchimedeanLocalField M) :
      w' = vM := by
    letI := w'
    letI := t'
    letI := h'
    have h : (v₀ M).HasExtension (v₀ E) := automatic
    apply ValuativeRel.ext
    funext x y
    exact propext ((restrict_relation h x y).trans (hr x y).symm)
  have eq := hs w t hw
  subst w
  exact ⟨t,hw⟩

lemma field_dvr (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsDiscreteValuationRing O[K] :=
  inferInstanceAs (IsDiscreteValuationRing ↥(v₀ K).integer)

end NumberField.Ramification.Restriction
