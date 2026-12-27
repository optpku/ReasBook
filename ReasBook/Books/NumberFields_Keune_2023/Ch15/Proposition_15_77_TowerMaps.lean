/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_NormTower

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFIndex
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFExist MulAction _root_.IntermediateField
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma adic_tower (E : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (r : HeightOneSpectrum (𝓞 E)) (q : HeightOneSpectrum (𝓞 L))
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    [Algebra (p.adicCompletion K) (r.adicCompletion E)]
    [ContinuousSMul (p.adicCompletion K) (r.adicCompletion E)]
    [IsScalarTower K (p.adicCompletion K) (r.adicCompletion E)]
    [Algebra (r.adicCompletion E) (q.adicCompletion L)]
    [ContinuousSMul (r.adicCompletion E) (q.adicCompletion L)]
    [IsScalarTower E (r.adicCompletion E) (q.adicCompletion L)] :
    IsScalarTower (p.adicCompletion K) (r.adicCompletion E) (q.adicCompletion L) := by
  let F := p.adicCompletion K
  let V := r.adicCompletion E
  let W := q.adicCompletion L
  refine IsScalarTower.of_algebraMap_eq fun z => congrFun
    (show ⇑(algebraMap F W) = (algebraMap V W) ∘ (algebraMap F V) from ?_) z
  apply (p.denseRange_algebraMap K).equalizer (continuous_algebraMap F W)
    ((continuous_algebraMap V W).comp (continuous_algebraMap F V))
  funext x
  change algebraMap F W (algebraMap K F x) = algebraMap V W (algebraMap F V (algebraMap K F x))
  rw [← IsScalarTower.algebraMap_apply K F W,← IsScalarTower.algebraMap_apply K F V,
    IsScalarTower.algebraMap_apply K E V,← IsScalarTower.algebraMap_apply E V W,
    ← IsScalarTower.algebraMap_apply K E W]

variable [IsAbelianGalois K L]
set_option maxHeartbeats 1800000 in
lemma cyclic_step (hn : ¬ IsCyclic Gal(L/K)) :
    ∃ E : IntermediateField K L, IsCyclic Gal(L/E) ∧ finrank K E < finrank K L := by
  haveI : Nontrivial Gal(L/K) := by
    rcases subsingleton_or_nontrivial Gal(L/K) with hs|hs
    · exact (hn ⟨⟨1,fun x => by simp [Subsingleton.elim x 1]⟩⟩).elim
    · exact hs
  obtain ⟨σ,hσ⟩ := exists_ne (1 : Gal(L/K))
  let H := Subgroup.zpowers σ
  let E := fixedField H
  have he : E.fixingSubgroup = H := fixingSubgroup_fixedField H
  haveI : IsCyclic E.fixingSubgroup := by rw [he]; infer_instance
  refine ⟨E,isCyclic_of_surjective E.fixingSubgroupEquiv E.fixingSubgroupEquiv.surjective,?_⟩
  have hn : 1 < finrank E L := by
    rw [show finrank E L = Nat.card H from finrank_fixedField_eq_card H]
    apply (Subgroup.one_lt_card_iff_ne_bot H).mpr
    intro h
    exact hσ (show σ ∈ (⊥ : Subgroup Gal(L/K)) from h ▸ (show σ ∈ H from Subgroup.mem_zpowers _))
  rw [← finrank_mul_finrank K E L]
  exact lt_mul_of_one_lt_right (finrank_pos) hn

end NumberField.NFIndex
