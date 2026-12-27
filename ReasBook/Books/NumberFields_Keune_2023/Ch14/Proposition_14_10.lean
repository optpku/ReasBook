/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_10_ArtinUnitSystem
public import NumberFields_Keune_2023.Ch13.Lemma_13_40
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
import Mathlib.Tactic.Group

/-! # Proposition 14.1 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Modulus

open scoped NumberField
open CategoryTheory CategoryTheory.Limits

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private theorem oneMod_one : (1 : Modulus K).oneModSubgroup = ⊤ := by
  apply top_unique
  intro α _
  constructor
  · intro p hp
    have hd := (finiteExponent_pos_iff_dvd (1 : Modulus K) p).mp hp
    rw [finitePart_one, Ideal.dvd_iff_le, top_le_iff] at hd
    exact (p.isPrime.ne_top hd).elim
  · intro v hv
    simp [infinitePart_one] at hv

private theorem induce_disjoint (m n : Modulus K) (h : Disjoint m n) :
    Disjoint (m.induce L) (n.induce L) := by
  rw [disjoint_iff_gcd_eq_one] at h ⊢
  apply modulus_ext
  · rw [finitePart_inf, induce_finitePart, induce_finitePart, ← Ideal.map_sup,
      ← finitePart_inf, h, finitePart_one, Ideal.map_top, finitePart_one]
  · rw [infinitePart_inf, infinitePart_one]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw₁,hw₂⟩
    obtain ⟨v₁,hv₁,h₁⟩ := (mem_induce_infinitePart m L).mp hw₁
    obtain ⟨v₂,hv₂,h₂⟩ := (mem_induce_infinitePart n L).mp hw₂
    letI := h₁
    letI := h₂
    have he : v₁ = v₂ := (InfinitePlace.LiesOver.comap_eq w v₁).symm.trans
      (InfinitePlace.LiesOver.comap_eq w v₂)
    have hm := congrArg infinitePart h
    rw [infinitePart_inf, infinitePart_one] at hm
    exact Set.notMem_empty v₁ (hm ▸ ⟨hv₁, by simpa [he] using hv₂⟩)

private theorem oneMod_sup_of_disjoint (m n : Modulus K) (h : Disjoint m n) :
    m.oneModSubgroup ⊔ n.oneModSubgroup = ⊤ := by
  rw [← oneMod_inf_eq_sup, (disjoint_iff_gcd_eq_one m n).mp h, oneMod_one]

private theorem norm_mem_oneMod (m : Modulus K) {α : Lˣ}
    (h : α ∈ (m.induce L).oneModSubgroup) :
    Units.map (Algebra.norm K : L →* K) α ∈ m.oneModSubgroup :=
  ⟨normUnit_congruence_core m h.1, normUnit_realPos_core m h.2⟩

private theorem normSubgroup_inf (m n : Modulus K) (h : Disjoint m n) :
    normUnitsOneModSubgroup m L ⊓ normUnitsOneModSubgroup n L =
      normUnitsOneModSubgroup (m*n) L := by
  apply le_antisymm
  · rintro γ ⟨hγ₁,hγ₂⟩
    obtain ⟨a₁,ha₁,b₁,hb₁,hab₁⟩ := Subgroup.mem_sup.mp hγ₁
    obtain ⟨a₂,ha₂,b₂,hb₂,hab₂⟩ := Subgroup.mem_sup.mp hγ₂
    obtain ⟨α₁,rfl⟩ := ha₁
    obtain ⟨α₂,rfl⟩ := ha₂
    let N : Lˣ →* Kˣ := Units.map (Algebra.norm K : L →* K)
    have hN := oneMod_sup_of_disjoint (m.induce L) (n.induce L) (induce_disjoint m n h)
    have hc : α₁⁻¹ * α₂ ∈ (m.induce L).oneModSubgroup ⊔ (n.induce L).oneModSubgroup := by
      rw [hN]
      trivial
    obtain ⟨u,hu,v,hv,huv⟩ := Subgroup.mem_sup.mp hc
    let α := α₁ * u
    have hα₁ : α⁻¹ * α₁ = u⁻¹ := by dsimp [α]; group
    have hα₂ : α⁻¹ * α₂ = v := by
      calc
        α⁻¹ * α₂ = u⁻¹ * (α₁⁻¹ * α₂) := by dsimp [α]; group
        _ = v := by rw [← huv]; group
    have h₁ : N α⁻¹ * γ ∈ m.oneModSubgroup := by
      rw [← hab₁]
      change N α⁻¹ * (N α₁ * b₁) ∈ m.oneModSubgroup
      rw [← mul_assoc, ← map_mul, hα₁]
      exact m.oneModSubgroup.mul_mem (norm_mem_oneMod m ((m.induce L).oneModSubgroup.inv_mem hu)) hb₁
    have h₂ : N α⁻¹ * γ ∈ n.oneModSubgroup := by
      rw [← hab₂]
      change N α⁻¹ * (N α₂ * b₂) ∈ n.oneModSubgroup
      rw [← mul_assoc, ← map_mul, hα₂]
      exact n.oneModSubgroup.mul_mem (norm_mem_oneMod n hv) hb₂
    apply Subgroup.mem_sup.mpr
    refine ⟨N α, ⟨α,rfl⟩, N α⁻¹ * γ, ?_, ?_⟩
    · rw [← sup_eq_mul_of_disjoint h, oneMod_sup_eq_inf]
      exact ⟨h₁,h₂⟩
    · rw [map_inv]; group
  · exact le_inf (normUnitsOneModSubgroup_antitone (le_mul_right m n))
      (normUnitsOneModSubgroup_antitone (le_mul_left m n))

private theorem normSubgroup_sup (m n : Modulus K) (h : Disjoint m n) :
    normUnitsOneModSubgroup m L ⊔ normUnitsOneModSubgroup n L = ⊤ := by
  apply top_unique
  rw [← oneMod_sup_of_disjoint m n h]
  exact sup_le_sup le_sup_right le_sup_right

private theorem comparison_bijective (m n : Modulus K) (h : Disjoint m n) :
    Function.Bijective ((artinUnitMapOfLe (L := L) (le_mul_right m n)).prod
      (artinUnitMapOfLe (le_mul_left m n))) := by
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro x hx
    obtain ⟨γ,rfl⟩ := QuotientGroup.mk'_surjective (normUnitsOneModSubgroup (m*n) L) x
    have h₁ : γ ∈ normUnitsOneModSubgroup m L :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Prod.fst hx)
    have h₂ : γ ∈ normUnitsOneModSubgroup n L :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd hx)
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← normSubgroup_inf m n h]
    exact ⟨h₁,h₂⟩
  · rintro ⟨x,y⟩
    obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective (normUnitsOneModSubgroup m L) x
    obtain ⟨β,rfl⟩ := QuotientGroup.mk'_surjective (normUnitsOneModSubgroup n L) y
    have hc : α⁻¹ * β ∈ normUnitsOneModSubgroup m L ⊔ normUnitsOneModSubgroup n L := by
      rw [normSubgroup_sup m n h]
      trivial
    obtain ⟨u,hu,v,hv,huv⟩ := Subgroup.mem_sup.mp hc
    refine ⟨(α*u : Kˣ), Prod.ext ?_ ?_⟩
    · change ((α*u : Kˣ) : artinUnitQuotient m L) = α
      apply QuotientGroup.eq_iff_div_mem.mpr
      have he : α*u / α = u := by
        rw [div_eq_mul_inv, mul_comm α u, mul_assoc, mul_inv_cancel, mul_one]
      rwa [he]
    · change ((α*u : Kˣ) : artinUnitQuotient n L) = β
      apply QuotientGroup.eq_iff_div_mem.mpr
      have he : α*u / β = v⁻¹ := by
        calc
          α * u / β = (α * (u*v)) * β⁻¹ * v⁻¹ := by
            rw [div_eq_mul_inv]
            calc
              α * u * β⁻¹ = (α * u * β⁻¹) * (v * v⁻¹) := by simp
              _ = (α * (u*v)) * β⁻¹ * v⁻¹ := by ac_rfl
          _ = v⁻¹ := by rw [huv]; group
      rw [he]
      exact (normUnitsOneModSubgroup n L).inv_mem hv

theorem isMultiplicative_artinUnitSystem (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    ArithmeticProjectiveSystem.IsMultiplicative (artinUnitSystem K L) := by
  intro m n h
  let F := artinUnitSystem K L
  let f : F.component (m*n) ⟶ AddCommGrpCat.of (F.component m × F.component n) :=
    AddCommGrpCat.ofHom ((ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n)).hom.prod
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)).hom)
  let b := AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)
  have hF : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 (comparison_bijective (L := L) m n h)
  change IsIso (biprod.lift (ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n))
    (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)))
  have he : f ≫ b.inv = biprod.lift
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n))
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)) := by
    apply biprod.hom_ext
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.fst = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst]
      rfl
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.snd = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd]
      rfl
  rw [← he]
  infer_instance

end Modulus

end NumberField
