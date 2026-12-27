/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Cut
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Tate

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

lemma restrict_ne (σ : Gal(E/F)) (hσ : σ ∉ H) : res σ ≠ 1 := by
  intro he
  have hh : σ ∈ (res).ker := MonoidHom.mem_ker.mpr he
  rw [IntermediateField.restrictNormalHom_ker,IntermediateField.fixingSubgroup_fixedField] at hh
  exact hσ hh

set_option maxHeartbeats 1500000 in
lemma fixed_integers (x : O[E]) :
    (∀ h : H, act F E h x = x) ↔ ∃ y : O[(IntermediateField.fixedField H)], algebraMap O[(IntermediateField.fixedField H)] O[E] y = x := by
  constructor
  · intro hx
    have hfix : (x:E) ∈ (IntermediateField.fixedField H) := (IntermediateField.mem_fixedField_iff H (x:E)).mpr
      (fun g hg => congrArg (fun z : O[E] => (z:E)) (hx ⟨g,hg⟩))
    let a : (IntermediateField.fixedField H) := ⟨x,hfix⟩
    have ha : a ∈ O[(IntermediateField.fixedField H)] :=
      (Valuation.HasExtension.val_map_le_one_iff (v₀ (IntermediateField.fixedField H)) (v₀ E) a).mp x.property
    exact ⟨⟨a,ha⟩,Subtype.ext rfl⟩
  · rintro ⟨y,rfl⟩ h
    exact Subtype.ext ((IntermediateField.mem_fixedField_iff H (y:(IntermediateField.fixedField H))).mp
      (y:(IntermediateField.fixedField H)).property h h.property)

lemma acts_restrict (σ : Gal(E/F)) (x : O[(IntermediateField.fixedField H)]) :
    act F E σ (algebraMap O[(IntermediateField.fixedField H)] O[E] x) = algebraMap O[(IntermediateField.fixedField H)] O[E] (act F (IntermediateField.fixedField H) (res σ) x) :=
  Subtype.ext (AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField H) σ (x:(IntermediateField.fixedField H))).symm

set_option maxHeartbeats 1500000 in
lemma span_restriction [Fintype H] (σ : Gal(E/F))
    (γ : O[E]) (hg : Algebra.adjoin O[F] {γ} = ⊤)
    (d : O[(IntermediateField.fixedField H)]) (hd : Algebra.adjoin O[F] {d} = ⊤) :
    Ideal.span {∏ t : H, (γ - act F E (σ*t) γ)} =
      Ideal.span {algebraMap O[(IntermediateField.fixedField H)] O[E] (d - act F (IntermediateField.fixedField H) (res σ) d)} := by
  have he := orbit_span (algebraMap O[(IntermediateField.fixedField H)] O[E]) γ d hg hd (act F E σ) (act F (IntermediateField.fixedField H) (res σ))
    ((act F E).comp H.subtype) (fixes_base F E σ) (fixes_base F (IntermediateField.fixedField H) _)
    (fun t => fixes_base F E t) ((generator_injective F E γ hg).comp Subtype.val_injective)
    (acts_restrict F E H σ) (fixed_integers F E H)
  simp only [map_mul]
  exact he

end NumberField.Ramification.Restriction
