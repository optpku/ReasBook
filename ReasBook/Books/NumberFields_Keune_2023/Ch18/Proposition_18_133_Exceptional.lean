/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open scoped ArithmeticFunction.Moebius

noncomputable section

universe u

namespace NumberField

open Classical in
/-- The trivial norm coefficient `d_G({1})` of a finite group `G`: the sum of the Möbius function
`μ` over the cyclic subgroups of `G`, i.e. the norm coefficient `d_G({1}) = ∑ μ(H : {1})` of the
trivial subgroup. -/
def trivialNormCoeff (G : Type u) [Group G] [Fintype G] : ℤ :=
  ∑ K ∈ (Finset.univ.filter (fun K : Subgroup G => IsCyclic ↥K)), μ (Nat.card ↥K)

/-- A finite group `G` is exceptional when its trivial norm coefficient vanishes,
`d_G({1}) = 0`. -/
def Exceptional (G : Type u) [Group G] [Fintype G] : Prop := trivialNormCoeff G = 0

/-- A finite group `G` is nonexceptional when its trivial norm coefficient does not vanish,
`d_G({1}) ≠ 0`. -/
def Nonexceptional (G : Type u) [Group G] [Fintype G] : Prop := trivialNormCoeff G ≠ 0

open Classical in
/-- Unfolding of the trivial norm coefficient: `d_G({1})` is the sum of `μ` over the cyclic
subgroups of `G`. -/
theorem trivialNormCoeff_def (G : Type u) [Group G] [Fintype G] :
    trivialNormCoeff G
      = ∑ K ∈ (Finset.univ.filter (fun K : Subgroup G => IsCyclic ↥K)),
          μ (Nat.card ↥K) := rfl

private theorem prodSubgroupCard {A B : Type*} [Group A] [Group B]
    (H : Subgroup A) (K : Subgroup B) :
    Nat.card (H.prod K) = Nat.card H * Nat.card K :=
  (Nat.card_congr (H.prodEquiv K).toEquiv).trans (Nat.card_prod _ _)

/-- Coprimality of the factor orders makes every subgroup a product of its projections. -/
private def prodSubgroupsEquiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hc : Nat.Coprime (Nat.card A) (Nat.card B)) :
    (Subgroup A × Subgroup B) ≃ Subgroup (A × B) where
  toFun P := P.1.prod P.2
  invFun J := (J.map (MonoidHom.fst A B), J.map (MonoidHom.snd A B))
  left_inv := by
    rintro ⟨H, K⟩
    apply Prod.ext
    · ext a
      exact ⟨fun ⟨z, hz, he⟩ ↦ he ▸ hz.1, fun ha ↦ ⟨(a, 1), ⟨ha, K.one_mem⟩, rfl⟩⟩
    · ext b
      exact ⟨fun ⟨z, hz, he⟩ ↦ he ▸ hz.2, fun hb ↦ ⟨(1, b), ⟨H.one_mem, hb⟩, rfl⟩⟩
  right_inv J := by
    let H := J.map (MonoidHom.fst A B)
    let K := J.map (MonoidHom.snd A B)
    change H.prod K = J
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.le_prod_iff.mpr ⟨le_rfl, le_rfl⟩)
    rw [prodSubgroupCard]
    have hHK : (Nat.card H).Coprime (Nat.card K) :=
      (hc.coprime_dvd_left H.card_subgroup_dvd_card).coprime_dvd_right K.card_subgroup_dvd_card
    exact Nat.le_of_dvd Nat.card_pos
      (hHK.mul_dvd_of_dvd_of_dvd (J.card_map_dvd _) (J.card_map_dvd _))

/-- Multiplicativity of the trivial norm coefficient: for finite groups `G₁` and `G₂` of
coprime order, `d_{G₁ × G₂}({1}) = d_{G₁}({1}) · d_{G₂}({1})`. -/
theorem trivialNormCoeff_prod {G₁ G₂ : Type u} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    trivialNormCoeff (G₁ × G₂) = trivialNormCoeff G₁ * trivialNormCoeff G₂ := by
  classical
  have hc : (Nat.card G₁).Coprime (Nat.card G₂) := by
    simpa only [Nat.card_eq_fintype_card] using hcop
  unfold trivialNormCoeff
  simp only [Finset.sum_filter]
  rw [← (prodSubgroupsEquiv hc).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K _
  change (if IsCyclic (H.prod K) then μ (Nat.card (H.prod K)) else 0) = _
  have hHK := (hc.coprime_dvd_left H.card_subgroup_dvd_card).coprime_dvd_right
    K.card_subgroup_dvd_card
  rw [(H.prodEquiv K).isCyclic, Group.isCyclic_prod_iff, prodSubgroupCard,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hHK]
  by_cases hH : IsCyclic H <;> by_cases hK : IsCyclic K <;> simp only [hH, hK, and_false, true_and, false_and, if_true, if_false, zero_mul, mul_zero]
  exact if_pos hHK

/-- Characterization of exceptional groups: `G` is exceptional exactly when `d_G({1}) = 0`. -/
theorem exceptional_iff (G : Type u) [Group G] [Fintype G] :
    Exceptional G ↔ trivialNormCoeff G = 0 := Iff.rfl

/-- Characterization of nonexceptional groups: `G` is nonexceptional exactly when
`d_G({1}) ≠ 0`. -/
theorem nonexceptional_iff (G : Type u) [Group G] [Fintype G] :
    Nonexceptional G ↔ trivialNormCoeff G ≠ 0 := Iff.rfl

/-- A finite group is nonexceptional exactly when it is not exceptional. -/
theorem nonexceptional_iff_not_exceptional (G : Type u) [Group G] [Fintype G] :
    Nonexceptional G ↔ ¬ Exceptional G := Iff.rfl

end NumberField
