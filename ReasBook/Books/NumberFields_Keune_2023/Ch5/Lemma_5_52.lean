/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Lemma_5_52_LogImage

/-! # Lemma 5.30 · Keune, *Number Fields* -/

@[expose] public section

universe u

open NumberField NumberField.InfinitePlace
open scoped NumberField

namespace NumberField.Units

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

instance instDiscreteTopology_psiUnitLattice : DiscreteTopology (psiUnitLattice K) := by
  classical
  let f (x : psiUnitLattice K) : unitLattice K :=
    ⟨fun w ↦ x.val w.val, by
      obtain ⟨u, hu⟩ := (mem_psiUnitLattice K _).mp x.property
      exact ⟨Additive.ofMul u, Submodule.mem_top, funext (fun w ↦ congrFun hu w.val)⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply Continuous.subtype_mk
    exact continuous_pi fun w ↦ (continuous_apply w.val).comp continuous_subtype_val
  · intro x y h
    obtain ⟨u, hu⟩ := (mem_psiUnitLattice K _).mp x.property
    obtain ⟨v, hv⟩ := (mem_psiUnitLattice K _).mp y.property
    have hc (w : InfinitePlace K) (hw : w ≠ dirichletUnitTheorem.w₀) : x.val w = y.val w :=
      congrArg (fun z : unitLattice K ↦ z.val ⟨w, hw⟩) h
    have hs (u : (𝓞 K)ˣ) : (∑ w, psiUnit K u w) = 0 := sum_mult_mul_log u
    have hx := hu ▸ hs u
    have hy := hv ▸ hs v
    apply Subtype.ext
    funext w
    by_cases hw : w = dirichletUnitTheorem.w₀
    · subst w
      rw [Fintype.sum_eq_add_sum_subtype_ne _ dirichletUnitTheorem.w₀] at hx hy
      have he : (∑ w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}, x.val w.val) =
          ∑ w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}, y.val w.val :=
        Finset.sum_congr rfl (fun w _ ↦ hc w.val w.property)
      linarith
    · exact hc w hw

theorem sum_psiUnit_eq_zero (ε : (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, psiUnit K ε w = 0 := sum_mult_mul_log ε

theorem sum_eq_zero_of_mem_psiUnitLattice {x : InfinitePlace K → ℝ}
    (hx : x ∈ psiUnitLattice K) : ∑ w : InfinitePlace K, x w = 0 := by
  obtain ⟨u, rfl⟩ := (mem_psiUnitLattice K _).mp hx
  exact sum_psiUnit_eq_zero K u

theorem psiUnitLattice_inter_closedBall_finite (r : ℝ) :
    ((psiUnitLattice K : Set (InfinitePlace K → ℝ)) ∩ Metric.closedBall 0 r).Finite := by
  letI : DiscreteTopology (psiUnitLattice K).toAddSubgroup := instDiscreteTopology_psiUnitLattice K
  have hc : IsClosed (psiUnitLattice K : Set (InfinitePlace K → ℝ)) :=
    (psiUnitLattice K).toAddSubgroup.isClosed_of_discrete
  have hd : IsDiscrete (psiUnitLattice K : Set (InfinitePlace K → ℝ)) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr (instDiscreteTopology_psiUnitLattice K)
  exact ((isCompact_closedBall (0 : InfinitePlace K → ℝ) r).inter_left hc).finite
    (hd.mono Set.inter_subset_left)

end

end NumberField.Units
