/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Codes
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingBoundary

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open Filter Topology mixedEmbedding mixedEmbedding.fundamentalCone

def signature (x : mixedSpace K) (w : InfinitePlace K) : Prop :=
  ∀ h : w.IsReal, 0 < x.1 ⟨w,h⟩

def sector (b : InfinitePlace K → Prop) : Set (mixedSpace K) :=
  {x | x ∈ normLeOne K ∧ signature x = b}

lemma sig_integer (a : 𝓞 K) : signature (mixedEmbedding K a) = signs a := by
  funext w
  simp only [signature,signs,mixedEmbedding_apply_isReal]

lemma sig_scale {r : ℝ} (hr : 0 < r) (x : mixedSpace K) : signature (r • x) = signature x := by
  funext w
  simp only [signature,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hr]

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma sig_near {x : mixedSpace K} (hx : x ∈ fundamentalCone K) :
    ∀ᶠ y in 𝓝 x, signature y = signature x := by
  simp only [funext_iff,Filter.eventually_all]
  intro w
  by_cases hw : w.IsReal
  · have h := mixedEmbedding.norm_ne_zero_iff.mp (norm_pos_of_mem hx).ne' w
    rw [normAtPlace_apply_of_isReal hw,norm_ne_zero_iff] at h
    have hc : ContinuousAt (fun y : mixedSpace K => y.1 ⟨w,hw⟩) x := by fun_prop
    rcases lt_or_gt_of_ne h with h|h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      exact propext ⟨fun H => False.elim ((not_lt.mpr (le_of_lt hy)) (H hw)),
        fun H => False.elim ((not_lt.mpr h.le) (H hw))⟩
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      exact propext ⟨fun _ _ => h,fun _ _ => hy⟩
  · exact Eventually.of_forall (fun _ => propext ⟨fun _ h => (hw h).elim,fun _ h => (hw h).elim⟩)

set_option maxHeartbeats 1300000 in
lemma edge (b : InfinitePlace K → Prop) :
    frontier (sector b) ⊆ frontier (normLeOne K) := by
  rintro x ⟨hc,hi⟩
  refine ⟨closure_mono (show sector b ⊆ normLeOne K from fun _ h => h.1) hc,?_⟩
  intro h
  have hs := sig_near (interior_subset h).1
  obtain ⟨y,hy,he⟩ := mem_closure_iff_nhds.mp hc _ hs
  apply hi
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hs,mem_interior_iff_mem_nhds.mp h] with z hz hz'
  exact ⟨hz',hz.trans (hy.symm.trans he.2)⟩

end NumberField.Modulus.NFRay
