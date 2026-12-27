/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Criterion

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFExist NFChange NFSKummer NFPowersGlobal _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L] [IsCyclic Gal(L/K)]

set_option maxHeartbeats 1800000 in
lemma root_generator (hn : 1 < finrank K L)
    (hζ : (primitiveRoots (finrank K L) K).Nonempty) :
    ∃ (a : Kˣ) (x : L), x^(finrank K L) = algebraMap K L (a : K) ∧
      IntermediateField.adjoin K ({x} : Set L) = ⊤ := by
  obtain ⟨x,⟨a,ha⟩,hx⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hζ
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero ha.symm
    rw [hx0,IntermediateField.adjoin_zero] at hx
    have he := congrArg (fun E : IntermediateField K L => finrank K E) hx
    simp only [IntermediateField.finrank_bot,IntermediateField.finrank_top'] at he
    exact hn.ne he
  exact ⟨Units.mk0 a ha0,x,ha.symm,hx⟩

set_option maxHeartbeats 1800000 in
lemma cyclic_finite (hn : 1 < finrank K L)
    (hζ : (primitiveRoots (finrank K L) K).Nonempty)
    (p : HeightOneSpectrum (𝓞 K)) (hv : vanishing L (finrank K L) {p} ∅)
    (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) q.asIdeal = ⊥ := by
  obtain ⟨a,x,hx,hgen⟩ := root_generator hn hζ
  obtain ⟨s,m,hs,_,ha⟩ := selected hn hζ a x hx hgen {p} ∅ hv {p}
  let i : s := ⟨p,hs (Finset.mem_singleton_self _)⟩
  obtain ⟨z,hz⟩ := (at_diag s (finrank K L) a i).mp (ha.1 i rfl)
  exact decomposition_bot (by omega) hζ a x hx hgen p z (congrArg Units.val hz) q

set_option maxHeartbeats 1800000 in
lemma cyclic_infinite (hn : 1 < finrank K L)
    (hζ : (primitiveRoots (finrank K L) K).Nonempty)
    (v : InfinitePlace K) (hv : vanishing L (finrank K L) ∅ {v}) :
    v.IsUnramifiedIn L := by
  obtain ⟨a,x,hx,hgen⟩ := root_generator hn hζ
  obtain ⟨s,m,_,hm,ha⟩ := selected hn hζ a x hx hgen ∅ {v} hv ∅
  apply positive_unramified (by omega) hζ a x hx hgen v
  intro hr
  exact (unitSignAt_eq_one_iff K a ⟨v,hr⟩).mp
    (ha.2 ⟨v,hm.symm ▸ Set.mem_univ v,hr⟩ rfl)

end NumberField.NFSplit
