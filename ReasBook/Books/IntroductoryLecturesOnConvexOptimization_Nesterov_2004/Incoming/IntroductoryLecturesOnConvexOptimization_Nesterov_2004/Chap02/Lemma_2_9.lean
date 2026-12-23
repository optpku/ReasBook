/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_8
import ReasLib.Optimization.EstimatingSequence.CenteredQuadratic

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_9.lean
The estimating-function recurrence starting from a centered quadratic stays centered
quadratic when every successor curvature is nonzero. Its textbook coefficients
`γ_k`, `v_k`, and `φ_k^*` are defined by the curvature, center, and value recursions. -/
#check (_root_.estimatingSequence_eq_canonicalQuadratic :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ),
    strongConvexEstimatingFunction μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α k =
      quadraticallyRegularizedObjective
        (fun _ ↦ estimatingSequenceValue f α y μ φ0Star γ0 v0 k)
        (estimatingSequenceCurvature μ γ0 α k)
        (estimatingSequenceCenter f α y μ γ0 v0 k))

#check (_root_.estimatingSequence_eq_canonicalQuadratic_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) (x : E),
    strongConvexEstimatingFunction μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α k x =
      estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
        (estimatingSequenceCurvature μ γ0 α k / 2) *
          ‖x - estimatingSequenceCenter f α y μ γ0 v0 k‖ ^ (2 : ℕ))

#check (_root_.estimatingSequenceCurvature :
  ∀
    (μ γ0 : ℝ)
    (α : ℕ → ℝ),
    ℕ → ℝ)

#check (_root_.estimatingSequenceCurvature_zero :
  ∀
    (μ γ0 : ℝ)
    (α : ℕ → ℝ),
    estimatingSequenceCurvature μ γ0 α 0 = γ0)

#check (_root_.estimatingSequenceCurvature_succ :
  ∀
    (μ γ0 : ℝ)
    (α : ℕ → ℝ)
    (k : ℕ),
    estimatingSequenceCurvature μ γ0 α (k + 1) =
      (1 - α k) * estimatingSequenceCurvature μ γ0 α k + α k * μ)

#check (_root_.estimatingSequenceCenter :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E),
    ℕ → E)

#check (_root_.estimatingSequenceCenter_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E),
    estimatingSequenceCenter f α y μ γ0 v0 0 = v0)

#check (_root_.estimatingSequenceCenter_succ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E)
    (k : ℕ),
    estimatingSequenceCenter f α y μ γ0 v0 (k + 1) =
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let yk := y k
      let gk := ∇ f yk
      (1 / gammaNext) •
        (((1 - α k) * gammaCurr) • estimatingSequenceCenter f α y μ γ0 v0 k +
          (α k * μ) • yk -
          α k • gk))

#check (_root_.estimatingSequenceValue :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E),
    ℕ → ℝ)

#check (_root_.estimatingSequenceValue_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E),
    estimatingSequenceValue f α y μ φ0Star γ0 v0 0 = φ0Star)

#check (_root_.estimatingSequenceValue_succ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (k : ℕ),
    estimatingSequenceValue f α y μ φ0Star γ0 v0 (k + 1) =
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
      let yk := y k
      let gk := ∇ f yk
      (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
        α k * f yk -
        (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) +
        (α k * (1 - α k) * gammaCurr / gammaNext) *
          ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk)))

#check (_root_.centered_quadratic_expand_about_point :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ)
    (x y c : E),
    (γ / 2) * ‖x - c‖ ^ (2 : ℕ) =
      (γ / 2) * ‖y - c‖ ^ (2 : ℕ) +
        γ * inner ℝ (x - y) (y - c) +
        (γ / 2) * ‖x - y‖ ^ (2 : ℕ))
