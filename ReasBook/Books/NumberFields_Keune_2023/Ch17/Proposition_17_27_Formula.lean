/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Relative

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma weighted_sum (A B : Type u) [Field A] [Field B] [Algebra A B] [ValuativeRel B]
    [FiniteDimensional A B] (j : ℕ) :
    (herbrandPhi A B ((j:ℝ)-1) + 1) * (Nat.card (ramificationFiltration A B 0):ℝ) =
      ∑ i ∈ Finset.range j, (Nat.card (ramificationFiltration A B (i:ℤ)):ℝ) := by
  cases j with
  | zero => simp [herbrandPhi_neg_one]
  | succ n =>
    have hr : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp
      omega
    have hn : (Nat.card (ramificationFiltration A B 0):ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α:=ramificationFiltration A B 0)).ne'
    rw [Nat.cast_succ,add_sub_cancel_right,herbrandPhi_natCast,hr,
      Finset.sum_insert (by simp),Nat.cast_zero,add_mul,div_mul_cancel₀ _ hn,one_mul,add_comm]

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

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma phi_of_restriction (σ : Gal(E/F)) (hσ : σ ∉ H) :
    (ramificationIndex (ramificationFiltration F (IntermediateField.fixedField H)) (res σ) : ℝ) =
      herbrandPhi (IntermediateField.fixedField H) E ((↑(ramificationIndexGH H (ramificationFiltration F E) σ).toNat:ℝ)-1)+1 := by
  letI := field_dvr E
  obtain ⟨n,hn⟩ := exists_ramificationFiltration_eq_bot (F:=F) (E:=E)
  have hc := sum_ramificationIndex_eq_sum_card H _ (start F E) (ramificationFiltration_antitone F E)
    (normal F E) ⟨n,by rw [hn n le_rfl];exact bot_le⟩ σ hσ
  have hh := (index_sum F E H σ hσ).trans hc
  have hnz : (Nat.card (ramificationFiltration (IntermediateField.fixedField H) E 0) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.card_pos (α:=ramificationFiltration (IntermediateField.fixedField H) E 0)).ne'
  apply mul_right_cancel₀ hnz
  rw [weighted_sum]
  have he := congrArg (fun n : ℕ => (n:ℝ)) hh
  push_cast at he
  rw [he]
  exact Finset.sum_congr rfl fun j _ => congrArg Nat.cast (level_card F E H j)

end NumberField.Ramification.Restriction
