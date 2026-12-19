/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_9_9
import ReasLib.Optimization.Algorithms.ConjugateGradient.Coefficients

universe u

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_9_10.lean
Definition 1.9.10 gives three nonlinear conjugate-gradient coefficient sequences in terms of
the objective `f`, iterates `xₖ`, and, for Dai–Yuan, search directions `pₖ`.
Definition 1.9.10 (1): Dai–Yuan.
-/
#check (_root_.NonlinearConjugateGradient.daiYuanBeta :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → E) → (ℕ → E) → ℕ → ℝ)

#check (_root_.NonlinearConjugateGradient.daiYuanBeta_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x p : ℕ → E) (k : ℕ),
    _root_.NonlinearConjugateGradient.daiYuanBeta f x p k =
      ‖∇ f (x (k + 1))‖ ^ 2 / inner ℝ (∇ f (x (k + 1)) - ∇ f (x k)) (p k))

/- Definition 1.9.10 (2): Fletcher–Reeves. -/
#check (_root_.NonlinearConjugateGradient.fletcherReevesBeta :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → E) → ℕ → ℝ)

#check (_root_.NonlinearConjugateGradient.fletcherReevesBeta_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) (k : ℕ),
    _root_.NonlinearConjugateGradient.fletcherReevesBeta f x k =
      ‖∇ f (x (k + 1))‖ ^ 2 / ‖∇ f (x k)‖ ^ 2)

/- Definition 1.9.10 (3): Polak–Ribière. -/
#check (_root_.NonlinearConjugateGradient.polakRibiereBeta :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → E) → ℕ → ℝ)

#check (_root_.NonlinearConjugateGradient.polakRibiereBeta_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) (k : ℕ),
    _root_.NonlinearConjugateGradient.polakRibiereBeta f x k =
      inner ℝ (∇ f (x (k + 1))) (∇ f (x (k + 1)) - ∇ f (x k)) / ‖∇ f (x k)‖ ^ 2)
