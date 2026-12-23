/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_4
import ReasLib.Analysis.Convex.SelfConcordance.NegativeLog

open scoped Gradient ConvexAnalysis.NewtonDecrement

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_7.lean
For every real perturbation parameter, the affine-log barrier is standard self-concordant
on the positive ray. Its cubic bound is expressed using the diagonal third Fréchet derivative,
which agrees with the third scalar derivative along a line on this open domain.
-/
#check (_root_.ConvexAnalysis.affineLogBarrier_isStandardSelfConcordantOn :
  ∀ ε : ℝ, ConvexAnalysis.IsStandardSelfConcordantOn (Set.Ioi (0 : ℝ))
    (ConvexAnalysis.affineLogBarrier ε))

#check (_root_.ConvexAnalysis.affineLogBarrier : ℝ → ℝ → ℝ)
#check (_root_.ConvexAnalysis.affineLogBarrier_apply :
  ∀ ε x : ℝ, ConvexAnalysis.affineLogBarrier ε x = ε * x - Real.log x)
#check (_root_.ConvexAnalysis.deriv_affineLogBarrier :
  ∀ ε x : ℝ, x ∈ Set.Ioi (0 : ℝ) →
    deriv (ConvexAnalysis.affineLogBarrier ε) x = ε - 1 / x)
#check (_root_.ConvexAnalysis.secondDeriv_affineLogBarrier :
  ∀ ε x : ℝ, x ∈ Set.Ioi (0 : ℝ) →
    iteratedDeriv 2 (ConvexAnalysis.affineLogBarrier ε) x = 1 / x ^ 2)
#check (_root_.ConvexAnalysis.affineLogBarrier_hasPositiveDefiniteHessianOn :
  ∀ ε : ℝ, ConvexAnalysis.HasPositiveDefiniteHessianOn (Set.Ioi (0 : ℝ))
    (ConvexAnalysis.affineLogBarrier ε))
#check (_root_.ConvexAnalysis.affineLogBarrier_newtonDecrement :
  ∀ (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)),
    λ[ConvexAnalysis.affineLogBarrier ε; x | hx] = |1 - ε * x|)
#check (_root_.ConvexAnalysis.affineLogBarrier_zero_newtonDecrement :
  ∀ (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)), λ[ConvexAnalysis.affineLogBarrier 0; x | hx] = 1)
#check (_root_.ConvexAnalysis.affineLogBarrier_zero_not_bddBelow :
  ¬ BddBelow (ConvexAnalysis.affineLogBarrier 0 '' Set.Ioi (0 : ℝ)))
#check (_root_.ConvexAnalysis.isMinOn_affineLogBarrier_inv :
  ∀ {ε : ℝ}, 0 < ε → IsMinOn (ConvexAnalysis.affineLogBarrier ε) (Set.Ioi (0 : ℝ)) (1 / ε))

#check (_root_.directionalSlice : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
#check (_root_.directionalSlice_apply :
  ∀ (f : ℝ → ℝ) (x u t : ℝ), directionalSlice f x u t = f (x + t * u))
#check (_root_.thirdDirectionalDerivative : (ℝ → ℝ) → ℝ → ℝ → ℝ)
#check (_root_.ConvexAnalysis.hessianLocalNorm : (ℝ → ℝ) → ℝ → ℝ → ℝ)
#check (_root_.ConvexAnalysis.hessianLocalNorm_def :
  ∀ (f : ℝ → ℝ) (x u : ℝ),
    ConvexAnalysis.hessianLocalNorm f x u = Real.sqrt (inner ℝ u (hessian f x u)))
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith : Set ℝ → NNReal → (ℝ → ℝ) → Prop)
#check (_root_.ConvexAnalysis.IsStandardSelfConcordantOn : Set ℝ → (ℝ → ℝ) → Prop)
#check (_root_.ConvexAnalysis.HasPositiveDefiniteHessianOn : Set ℝ → (ℝ → ℝ) → Prop)
#check (_root_.ConvexAnalysis.newtonDecrement : (ℝ → ℝ) → ℝ → ℝ)
#check (_root_.ConvexAnalysis.NewtonDecrement.ofPosDefMem :
  ∀ (f : ℝ → ℝ) (x : ℝ) {dom : Set ℝ} [ConvexAnalysis.HasPositiveDefiniteHessianOn dom f],
    x ∈ dom → ℝ)
#check (_root_.ConvexAnalysis.NewtonDecrement.ofPosDefMem_def :
  ∀ (f : ℝ → ℝ) (x : ℝ) {dom : Set ℝ} [ConvexAnalysis.HasPositiveDefiniteHessianOn dom f]
    (hx : x ∈ dom), ConvexAnalysis.NewtonDecrement.ofPosDefMem f x hx =
      Real.sqrt (inner ℝ (∇ f x) ((hessian f x).inverse (∇ f x))))
