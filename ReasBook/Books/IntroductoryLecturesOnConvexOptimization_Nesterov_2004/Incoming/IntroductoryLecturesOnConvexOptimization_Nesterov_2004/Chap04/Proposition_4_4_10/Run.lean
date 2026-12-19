/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_1_5
import ReasLib.Optimization.Algorithms.Newton.CubicMinimizer

/-!
# Extending an accepted first step to a complete run of (4.1.16)

The subsequent parameters are all equal to the Hessian Lipschitz
constant. A single family of global minimizer maps is used throughout.
-/

noncomputable section

namespace CubicRadius

open scoped Gradient
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {L : NNReal} {M : ℝ} {x z : E}

theorem extend (hf : f ∈ C22[L]) (hc : ConvexOn ℝ univ f)
    (hm : M ∈ Ioc (0 : ℝ) L)
    (he : ∇ f x + hessian f x (z-x) = -((M / 2 * ‖z-x‖) • (z-x)))
    (ha : f z ≤ cubicRegularizationQuadraticApproximation f M x z) :
    ∃ (s : ℝ → E → E) (m : CubicRegularizationMethod f s M L x),
      m 1 = z ∧ ∀ k : ℕ, m.regularization (k+1) = L := by
  classical
  have hl := hf.toHessianLipschitzOn isOpen_univ convex_univ
  have hex (p : ℝ) (hp : 0 < p) (u : E) :
      ∃ v, IsMinOn (cubicRegularizationQuadraticApproximation f p u) univ v ∧
        (p = M → u = x → v = z) := by
    by_cases h : p = M ∧ u = x
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨z, CubicComparison.isMinOn_of_stationary hl hc hp.le he, fun _ _ => rfl⟩
    obtain ⟨v, hv⟩ := CubicComparison.exists_minimizer hl hc hp u
    exact ⟨v, hv, fun h₁ h₂ => False.elim (h ⟨h₁, h₂⟩)⟩
  let s (p : ℝ) (u : E) := if hp : 0 < p then (hex p hp u).choose else u
  have hmin (p : ℝ) (hp : 0 < p) (u : E) :
      IsMinOn (cubicRegularizationQuadraticApproximation f p u) univ (s p u) := by
    unfold s
    rw [dif_pos hp]
    exact (hex p hp u).choose_spec.1
  have hz : s M x = z := by
    unfold s
    rw [dif_pos hm.1]
    exact (hex M hm.1 x).choose_spec.2 rfl rfl
  let r (k : ℕ) := if k = 0 then M else (L : ℝ)
  have hr (k : ℕ) : r k ∈ Icc M (2 * L) := by
    have := hm.2
    unfold r
    split <;> constructor <;> linarith [hm.1]
  have hp (k : ℕ) : 0 < r k := hm.1.trans_le (hr k).1
  let seq : ℕ → E := Nat.rec x (fun k u => s (r k) u)
  let step (k : ℕ) : CubicRegularizationMapping f (r k) :=
    ⟨s (r k), hmin _ (hp k)⟩
  have hacc (k : ℕ) : f (step k (seq k)) ≤ EReal.toReal
      (SetConstrainedMinimizationProblem.optimalValue
        (cubicRegularizationProblem f (r k) (seq k))) := by
    rw [cubicRegularizationProblem_optimalValue_toReal_eq_of_isMinOn ((step k).isMinOn (seq k))]
    cases k with
    | zero =>
      change f (s M x) ≤ cubicRegularizationQuadraticApproximation f M x (s M x)
      rwa [hz]
    | succ k =>
      exact objective_le_cubicRegularizationQuadraticApproximation_of_mem_of_le_hessianLipschitz
        hl (mem_univ _) (mem_univ _) (le_refl (L : ℝ))
  exact ⟨s, ⟨seq, r, step, fun _ _ => rfl, hm, rfl, hr, hacc, fun _ => rfl⟩, hz, fun _ => rfl⟩

end CubicRadius
