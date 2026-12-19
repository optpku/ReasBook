/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.BestValue.GradientNorm

open scoped Gradient

universe u

/-
Source-facing notation for Definition 2.23: `g[f; x; k, T | h]` is the textbook quantity
`g_{k,T}` attached to the objective `f`, iterate sequence `x`, and window proof `h : k ≤ T`.
-/
namespace MinGradientNormAlongIterates

scoped notation:max "g[" f ";" x ";" k "," T "|" h "]" =>
  minGradientNormAlongIterates f x k T h

end MinGradientNormAlongIterates

open scoped MinGradientNormAlongIterates

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_23.lean:
For iterates of a differentiable objective on a real Hilbert space, the textbook quantity `g_{k,T}`
is the least sampled gradient norm over the inclusive window `k ≤ i ≤ T`. -/
#check (_root_.minGradientNormAlongIterates :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → E) → ∀ (k T : ℕ), k ≤ T → ℝ)

#check (_root_.minGradientNormAlongIterates_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) (k T : ℕ) (h : k ≤ T),
    g[f; x; k, T | h] =
      (Finset.Icc k T).inf' (Finset.nonempty_Icc.2 h) (fun i ↦ ‖∇ f (x i)‖))

#check (_root_.minGradientNormAlongIterates.le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) {k T i : ℕ} (h : k ≤ T),
    k ≤ i → i ≤ T → g[f; x; k, T | h] ≤ ‖∇ f (x i)‖)

#check (_root_.minGradientNormAlongIterates.exists_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) {k T : ℕ} (h : k ≤ T),
    ∃ i, k ≤ i ∧ i ≤ T ∧ g[f; x; k, T | h] = ‖∇ f (x i)‖)
