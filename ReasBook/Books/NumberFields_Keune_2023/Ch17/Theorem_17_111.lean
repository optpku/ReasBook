/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_110
public import NumberFields_Keune_2023.Ch17.Theorem_17_36
public import NumberFields_Keune_2023.Ch16.Theorem_16_25

/-! # Theorem 17.48 · Keune, *Number Fields* -/

@[expose] public noncomputable section
universe u
open scoped IsMulCommutative
open IntermediateField
namespace NumberField.Ramification
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "U[" K "]" => unitFiltration O[K]
local notation "V[" A "," B "]" => ramificationFiltration A B
open _root_.LocalField _root_.LocalField.NFArithmetic _root_.LocalField.NFArtin
open NumberFieldText.Ch17
variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E]

lemma inverse_int_rel (i : ℤ) (hi : -1 ≤ i) :
    herbrandPhi F E (inverseHerbrandInt F E i) = (i:ℝ) := by
  obtain ⟨s,hs⟩ := NormTower.by_degree _ F E rfl i hi
  have he : psi (herbrandPhiHomeomorph F E) (i:ℝ) = (s:ℝ) := by
    rw [← hs.2.1,← herbrandPhiHomeomorph_apply,psi,Homeomorph.symm_apply_apply]
  rw [inverseHerbrandInt,he,Int.floor_intCast]
  exact hs.2.1

lemma real_level (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (p n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i) :
    ramificationGroupAt F E (psi (herbrandPhiHomeomorph F E) (i:ℝ)) = V[F,E] (p i) := by
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  have h := norm_estimate_at_inverse i (p i) hi (hp i hi)
  rw [← hp i hi,← herbrandPhiHomeomorph_apply,psi,Homeomorph.symm_apply_apply]
  exact NormTower.at_integer F E _ h.1

variable [CharZero F]

set_option maxHeartbeats 550000 in
lemma upstairs_killed (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (p n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i)
    (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (fixedField H)]
    [TopologicalSpace (fixedField H)] [IsNonarchimedeanLocalField (fixedField H)]
    (h : V[F,E] (p i) ≤ H) :
    upperRamification (V[F,fixedField H]) (inverseHerbrandInt F (fixedField H)) i = ⊥ := by
  letI : (v₀ (fixedField H)).HasExtension (v₀ E) := automatic
  letI : IsGaloisCharZeroExtension F E :=
    ⟨inferInstance,inferInstance,inferInstance,charZero_of_injective_algebraMap
      (algebraMap F E).injective,inferInstance⟩
  letI : IsAbelianGalois F (fixedField H) := .of_algHom (fixedField H).val
  have he := map_upperRamificationGroup_eq F E H (i:ℝ)
  dsimp only [ramificationQuotientAt,upperRamificationGroup,upperRamificationAt] at he
  rw [real_level F E p hp i hi,real_level F (fixedField H) _ (inverse_int_rel F (fixedField H)) i hi] at he
  have hb : (V[F,E] (p i)).map (QuotientGroup.mk' H) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']; exact h
  rw [hb,Subgroup.map_bot] at he
  exact he.symm

def arithmeticArtin : ArtinMap F E :=
  ⟨arithmetic F E, arithmetic_ker F E, arithmetic_surjective F E⟩

set_option maxHeartbeats 550000 in
lemma units_fix_subfield (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (p n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i)
    (H : Subgroup Gal(E/F)) (h : V[F,E] (p i) ≤ H) :
    (arithmeticArtin F E).unitFiltrationImage i ≤ H := by
  let K := fixedField H
  letI : IsAbelianGalois F K := .of_algHom K.val
  obtain ⟨v,t,hK,hF⟩ := _root_.LocalField.NFArtin.extend F K
  have hk := upstairs_killed F E p hp i hi H h
  have hh := (upper_artin_image_trivial_iff_upper_ramification_trivial F K
    (arithmeticArtin F K) _ (inverse_int_rel F K) i hi).mpr hk
  rintro _ ⟨a,ha,rfl⟩
  have he : arithmetic F K a = 1 := by
    have hv : arithmetic F K a ∈ (arithmeticArtin F K).unitFiltrationImage i := ⟨a,ha,rfl⟩
    rw [hh] at hv
    exact hv
  change arithmetic F E a ∈ H
  have hf : arithmetic F E a ∈ fixingSubgroup K := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx' := restrictAlong_commutes K.val (arithmetic F E a) (⟨x,hx⟩ : K)
    rw [arithmetic_restrict,he] at hx'
    exact hx'.symm
  rwa [show fixingSubgroup K = H from fixingSubgroup_fixedField H] at hf

theorem unitFiltrationImage_eq_upperRamification (p : ℤ → ℤ)
    (hp : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (p n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i) :
    (arithmeticArtin F E).unitFiltrationImage i =
      upperRamification (V[F,E]) p i := by
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  exact Subgroup.eq_of_le_of_card_ge (units_fix_subfield F E p hp i hi _ le_rfl)
    (upper_artin_image_card F E (arithmeticArtin F E) p hp i hi).symm.le

theorem unitFiltrationImage_eq_of_family
    {θ : (K : Type u) → [Field K] → [Algebra F K] → [FiniteDimensional F K] →
      [IsAbelianGalois F K] → Fˣ →* Gal(K/F)} (hθ : IsArtinFamily F θ)
    (p : ℤ → ℤ) (hp : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (p n) = (n : ℝ))
    (i : ℤ) (hi : -1 ≤ i) :
    (U[F] i).map (θ E) = upperRamification (V[F,E]) p i := by
  rw [eq_arithmetic_of_isArtinFamily hθ E]
  exact unitFiltrationImage_eq_upperRamification F E p hp i hi

end NumberField.Ramification
