/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Transfer

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus MulAction _root_.IntermediateField InfinitePlace
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- At a ramified infinite place the stabilizer has order two. Apply the
cyclic argument to its fixed field, which already contains both square roots of 1. -/
lemma infinite_full (m : Modulus K) (hm : m.IsRepresentableModulo L)
    (v : InfinitePlace K) (hv : v ∉ m.infinitePart) : v.IsUnramifiedIn L := by
  intro w hw
  by_contra hn
  have hram : w.IsRamified K := hn
  let H := stabilizer Gal(L/K) w
  let F := fixedField H
  have hH : Nat.card H = 2 := isRamified_iff_card_stabilizer_eq_two.mp hram
  have he : finrank F L = 2 := (finrank_fixedField_eq_card H).trans hH
  letI : IsCyclic Gal(L/F) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank F L).trans he)
  have hz : (primitiveRoots (finrank F L) F).Nonempty := by
    rw [he]
    exact ⟨-1,(mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm)⟩
  have ht : stabilizer Gal(L/F) w = ⊤ := by
    apply top_unique
    intro τ _
    obtain ⟨g,rfl⟩ := F.fixingSubgroupEquiv.surjective τ
    change g.val ∈ H
    exact (show F.fixingSubgroup ≤ H from (fixingSubgroup_fixedField H).le) g.property
  let u := w.comap (algebraMap F L)
  have hu : u ∉ (m.induce F).infinitePart := by
    intro h
    obtain ⟨t,ht',h'⟩ := (mem_induce_infinitePart m F).mp h
    have hv' : u.comap (algebraMap K F) = v := by
      rw [show u = w.comap (algebraMap F L) from rfl,← comap_comp,
        ← IsScalarTower.algebraMap_eq K F L]
      exact hw
    exact hv (((LiesOver.comap_eq u t).symm.trans hv') ▸ ht')
  have hgt : 1 < finrank F L := by omega
  have hh : u.IsUnramifiedIn L := by
    apply cyclic_infinite hgt hz u
    refine transfer m hm (AlgEquiv.restrictScalarsHom K) ?_ (AlgEquiv.restrictScalars_injective K)
      hgt hz ∅ {u} (fun _ _ _ h => h.elim) ?_
    · intro σ
      apply AlgEquiv.ext
      intro x
      exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x).symm
    · rintro _ rfl
      exact hu
  have hs := (hh w rfl).stabilizer_eq_bot
  have hd := congrArg (fun S : Subgroup Gal(L/F) => Nat.card S) (ht.symm.trans hs)
  rw [Subgroup.card_top,Subgroup.card_bot,IsGalois.card_aut_eq_finrank,he] at hd
  contradiction

end NumberField.NFSplit
