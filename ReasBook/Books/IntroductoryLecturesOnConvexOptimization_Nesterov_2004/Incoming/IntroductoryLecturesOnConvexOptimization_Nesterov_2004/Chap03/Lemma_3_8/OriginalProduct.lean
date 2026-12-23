/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_8

/-! A counterexample to the unrestricted product in Lemma 3.1.8.
All values are finite and both base points are interior. -/

open scoped Pointwise WithTopConvexAnalysis
open Set WithTopConvexAnalysis

namespace ScalarCompositionRegression

noncomputable section

def innerFn (x : ℝ) : WithTop ℝ := ↑(max x 0)
def outerFn (r : ℝ) : WithTop ℝ := ↑|r|

theorem witness :
    ConvexOn ℝ (dom innerFn) (withTopRealPart innerFn) ∧
    ConvexOn ℝ (dom outerFn) (withTopRealPart outerFn) ∧
    MonotoneOn outerFn (withTopRealPart innerFn '' dom innerFn) ∧
    (0 : ℝ) ∈ interior (dom innerFn) ∧
    withTopRealPart innerFn 0 ∈ interior (dom outerFn) ∧
    ∂ (monotoneConvexComp outerFn innerFn)(0) ≠
      convexHull ℝ (∂ outerFn((withTopRealPart innerFn 0)) • ∂ innerFn(0)) := by
  have hi : dom innerFn = univ := by ext; simp [innerFn]
  have ho : dom outerFn = univ := by ext; simp [outerFn]
  have hz : withTopRealPart innerFn 0 = 0 := by simp [withTopRealPart,innerFn]
  have h₀ : (0 : ℝ) ∈ dom innerFn := by simp [hi]
  have h₁ : (0 : ℝ) ∈ dom outerFn := by simp [ho]
  refine ⟨?_,?_,?_,by simp [hi],by simp [ho],?_⟩
  · rw [hi]
    exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  · rw [ho]
    exact convexOn_norm convex_univ
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hxy
    change (↑|max x 0| : WithTop ℝ) ≤ ↑|max y 0|
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
    exact WithTop.coe_le_coe.mpr hxy
  · have h1 : (1 : ℝ) ∈ ∂ innerFn(0) := by
      refine (mem_subdifferential_iff_inner_le h₀).mpr fun y _ => ?_
      simp [RCLike.inner_apply, withTopRealPart, innerFn]
    have h2 : (-1 : ℝ) ∈ ∂ outerFn((withTopRealPart innerFn 0)) := by
      rw [hz]
      refine (mem_subdifferential_iff_inner_le h₁).mpr fun y _ => ?_
      simpa [RCLike.inner_apply, withTopRealPart, outerFn] using (neg_le_abs y)
    intro he
    have hmem : (-1 : ℝ) ∈ ∂ (monotoneConvexComp outerFn innerFn)(0) := by
      rw [he]
      exact subset_convexHull _ _ (Set.mem_smul.mpr ⟨-1,h2,1,h1,by simp⟩)
    have hm : (-1 : ℝ) ∈ dom innerFn := by simp [hi]
    have hm' : (-1 : ℝ) ∈ dom (monotoneConvexComp outerFn innerFn) :=
      monotoneConvexComp_dom_iff.mpr ⟨hm,by simp [ho]⟩
    have h := (mem_subdifferential_iff.mp hmem).2 hm'
    rw [monotoneConvexComp_apply_of_mem_effectiveDomain h₀,
      monotoneConvexComp_apply_of_mem_effectiveDomain hm] at h
    norm_num [withTopRealPart,innerFn,outerFn,RCLike.inner_apply] at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (WithTop.coe_le_coe.mp h)

/-- The old statement allowed all outer subgradients under monotonicity on the image. -/
theorem not_subdifferential_monotoneConvexComp_eq_convexHull :
    ¬ ∀ {ψ φ : ℝ → WithTop ℝ} {x : ℝ},
      ConvexOn ℝ (dom ψ) (withTopRealPart ψ) → ConvexOn ℝ (dom φ) (withTopRealPart φ) →
      MonotoneOn φ (withTopRealPart ψ '' dom ψ) → x ∈ interior (dom ψ) →
      ∂ (monotoneConvexComp φ ψ)(x) =
        convexHull ℝ (∂ φ((withTopRealPart ψ x)) • ∂ ψ(x)) := by
  intro h
  obtain ⟨hψ, hφ, hmono, hx, _, hne⟩ := witness
  exact hne (h hψ hφ hmono hx)

end

end ScalarCompositionRegression
