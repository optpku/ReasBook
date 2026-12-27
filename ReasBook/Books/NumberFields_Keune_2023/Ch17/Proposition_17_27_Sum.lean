/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Fixed
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Inertia

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open IntermediateField
variable (H : Subgroup Gal(E/F)) [H.Normal]
variable [ValuativeRel (IntermediateField.fixedField H)] [TopologicalSpace (IntermediateField.fixedField H)] [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
   [(v₀ F).HasExtension (v₀ (IntermediateField.fixedField H))] [(v₀ (IntermediateField.fixedField H)).HasExtension (v₀ E)]
   [FiniteDimensional (IntermediateField.fixedField H) E]
local notation "res" => AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)

lemma translate_outside (σ : Gal(E/F)) (hσ : σ ∉ H) (t : H) :
    σ * (t:Gal(E/F)) ≠ 1 := by
  intro he
  apply hσ
  rw [eq_inv_of_mul_eq_one_left he]
  exact H.inv_mem t.property

set_option maxHeartbeats 1500000 in
lemma index_sum [Fintype H] (σ : Gal(E/F)) (hσ : σ ∉ H) :
    ramificationIndex (ramificationFiltration F (IntermediateField.fixedField H)) (res σ) *
      Nat.card (ramificationFiltration (IntermediateField.fixedField H) E 0) =
      ∑ t : H, ramificationIndex (ramificationFiltration F E) (σ * t) := by
  letI := field_dvr E
  letI := field_dvr (IntermediateField.fixedField H)
  letI := integral_torsionFree (IntermediateField.fixedField H) E
  obtain ⟨γ,hg⟩ := NumberField.LocalField.exists_adjoin_eq_top_canonical_integer (F:=F) (E:=E)
  obtain ⟨δ,hd⟩ := NumberField.LocalField.exists_adjoin_eq_top_canonical_integer (F:=F) (E:=(IntermediateField.fixedField H))
  have h := span_restriction F E H σ γ hg δ hd
  have h1 := congrArg (Ideal.map (algebraMap O[(IntermediateField.fixedField H)] O[E]))
    (span_index F (IntermediateField.fixedField H) (res σ) (restrict_ne F E H σ hσ) δ hd)
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_pow,map_maximal,inertia_order,
    ← pow_mul,mul_comm] at h1
  have h2 : Ideal.span {∏ t : H, (γ - act F E (σ*t) γ)} =
      P[E]^(∑ t : H, ramificationIndex (ramificationFiltration F E) (σ*t)) := by
    rw [← Ideal.prod_span_singleton,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun t _ => span_index F E _ (translate_outside F E H σ hσ t) γ hg)
  exact exponent_eq ((h.trans h1).symm.trans h2)

end NumberField.Ramification.Restriction
