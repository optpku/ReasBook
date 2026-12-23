/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance
import ReasLib.Analysis.Convex.BarrierClosure

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open Filter Topology

namespace IsSelfConcordantOnWith

/-- Theorem 5.1.3 on p. 335. The definition used locally records differential
properties. Include the standing closed convex assumption on the extension
by infinity from §5.1.3. -/
theorem tendsto_atTop_of_frontier
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantOnWith dom Mf f)
    (hc : ClosedConvexFunction (fenchelPrimalExtension dom f))
    {x : ℕ → E} {z : E} (hx : ∀ k, x k ∈ dom)
    (ht : Tendsto x atTop (𝓝 z)) (hz : z ∈ frontier dom) :
    Tendsto (fun k => f (x k)) atTop atTop :=
  hc.tendsto_atTop_of_frontier h.isOpen_domain (Eventually.of_forall hx) ht hz

/-- The boundary condition recovers precisely the missing closedness. -/
theorem closed_iff_boundary_growth
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantOnWith dom Mf f) :
    ClosedConvexFunction (fenchelPrimalExtension dom f) ↔
      ∀ x : ℕ → E, ∀ z ∈ frontier dom, (∀ k, x k ∈ dom) →
        Tendsto x atTop (𝓝 z) → Tendsto (fun k => f (x k)) atTop atTop := by
  refine ⟨fun hc _ _ hz hx ht => h.tendsto_atTop_of_frontier hc hx ht hz, ?_⟩
  intro hb
  refine h.convexOn.closed_extension_of_boundary_growth h.contDiffOn.continuousOn ?_
  exact fun x z hz ht => hb (fun n => x n) z hz (fun n => (x n).property) ht

/-- On the open positive ray the zero function satisfies the local derivative
condition everywhere and stays bounded at the excluded endpoint. -/
theorem differential_condition_without_boundary_growth :
    IsSelfConcordantOnWith (Set.Ioi (0 : ℝ)) 1 (fun _ => 0) ∧
      ∃ x : ℕ → ℝ, (∀ n, x n ∈ Set.Ioi (0 : ℝ)) ∧
        Tendsto x atTop (𝓝 0) ∧ (0 : ℝ) ∈ frontier (Set.Ioi (0 : ℝ)) ∧
        ¬ Tendsto (fun _ : ℕ => (0 : ℝ)) atTop atTop := by
  constructor
  · refine ⟨isOpen_Ioi, contDiffOn_const, convexOn_const _ (convex_Ioi _), ?_⟩
    intro x _ u
    have hv : thirdDirectionalDerivative (fun _ : ℝ => (0 : ℝ)) x u = 0 := by
      change iteratedDeriv 3 (fun _ : ℝ => (0 : ℝ)) 0 = 0
      simp
    rw [hv, abs_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (hessianLocalNorm_nonneg _ _ _) _)
  · refine ⟨fun n => (1 : ℝ) / (n + 1), fun n => Set.mem_Ioi.mpr (by positivity),
      tendsto_one_div_add_atTop_nhds_zero_nat, by simp, ?_⟩
    intro ht
    obtain ⟨_, h⟩ := (ht.eventually (eventually_gt_atTop 0)).exists
    exact lt_irrefl _ h

-- Positive scaling leaves the domain open and preserves `C³` regularity and convexity.
-- The third directional derivative scales by `α` and the Hessian local norm by `√α`.
/-- Corollary 5.1.3: if `f` is self-concordant on `dom` with constant `Mf`, then for every
positive scalar `α` the rescaled function `(α : ℝ) • f` is self-concordant on the same domain
with constant `Mf / √α`. -/
theorem pos_smul_of_pos
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (h : IsSelfConcordantOnWith dom Mf f) (α : NNReal) (hα : 0 < α) :
    IsSelfConcordantOnWith dom (Mf / NNReal.sqrt α) ((α : ℝ) • f) := by
  apply iff_canonical.mpr
  simpa only [Units.val_mk0] using
    _root_.ConvexAnalysis.IsSelfConcordantOnWith.pos_smul
      (iff_canonical.mp h) (Units.mk0 α (ne_of_gt hα))

end IsSelfConcordantOnWith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_1_3.lean
Corollary 5.1.3. -/
#check (_root_.IsSelfConcordantOnWith.pos_smul_of_pos :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {dom : Set V} {Mf : NNReal} {f : V → ℝ},
    IsSelfConcordantOnWith dom Mf f → ∀ (α : NNReal), 0 < α →
      IsSelfConcordantOnWith dom (Mf / NNReal.sqrt α) ((α : ℝ) • f))

end
