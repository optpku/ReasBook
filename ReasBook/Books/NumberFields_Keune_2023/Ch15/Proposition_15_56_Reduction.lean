/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Transfer
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma prime_part (P : Ideal (𝓞 L)) (h : stabilizer Gal(L/K) P ≠ ⊥) :
    ∃ (q : ℕ) (_ : q.Prime) (F : IntermediateField K L),
      finrank F L = q ∧ stabilizer Gal(L/F) P = ⊤ := by
  let H := stabilizer Gal(L/K) P
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show Nat.card H ≠ 1 from
    fun he => h (H.eq_bot_of_card_eq he))
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' q hd
  let F := fixedField (Subgroup.zpowers (σ : Gal(L/K)))
  refine ⟨q,hq,F,?_,?_⟩
  · unfold F
    rw [finrank_fixedField_eq_card,Nat.card_zpowers,Subgroup.orderOf_coe,hσ]
  · apply top_unique
    intro τ _
    obtain ⟨g,rfl⟩ := F.fixingSubgroupEquiv.surjective τ
    change g.val ∈ H
    have hh : F.fixingSubgroup ≤ H := (fixingSubgroup_fixedField _).le.trans
      (Subgroup.zpowers_le.mpr σ.property)
    exact hh g.property

set_option maxHeartbeats 1800000 in
lemma joint_injective {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra K F] [Algebra K E] [Algebra F E] [Algebra F L] [Algebra L E]
    [IsScalarTower K F E] [IsScalarTower K L E]
    (A B : IntermediateField F E) (a : L ≃ₐ[F] A)
    [Algebra K B] [IsScalarTower K B E]
    (hs : A ⊔ B = ⊤) (he : ∀ x : L, algebraMap L E x = (a x : E)) :
    Function.Injective ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K) : Gal(E/B) →* Gal(L/K)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro σ hσ
  have h : (σ.restrictScalars K).restrictNormal L = 1 := hσ
  have hh : σ.restrictScalars F ∈ (A ⊔ B).fixingSubgroup := by
    rw [fixingSubgroup_sup]
    constructor
    · apply (mem_fixingSubgroup_iff _ _).mpr
      intro x hx
      obtain ⟨y,hy⟩ := a.surjective ⟨x,hx⟩
      have he' : algebraMap L E y = x := (he y).trans (congrArg Subtype.val hy)
      rw [← he']
      change (σ.restrictScalars K) (algebraMap L E y) = _
      rw [← AlgEquiv.restrictNormal_commutes _ L y,h,AlgEquiv.one_apply]
    · exact (mem_fixingSubgroup_iff _ _).mpr fun x hx => σ.commutes (⟨x,hx⟩ : B)
  rw [hs,fixingSubgroup_top,Subgroup.mem_bot] at hh
  exact Subgroup.mem_bot.mpr (AlgEquiv.restrictScalars_injective F hh)

end NumberField.NFSplit
