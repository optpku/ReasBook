/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Lipschitz

universe u

open scoped ConvexLipschitz

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_64.lean
Definition 3.64. The class `𝓕_M^{0,0}(Q)`, written `𝓕⁰⁰[M](Q)`, consists of the
real-valued functions that are convex on the feasible set `Q` and `M`-Lipschitz on `Q`.
-/
#check (@_root_.ConvexLipschitzOn :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E],
    Set E → NNReal → (E → ℝ) → Prop)

#check (@_root_.mem_F00_iff :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {Q : Set E} {M : NNReal} {f : E → ℝ},
    f ∈ 𝓕⁰⁰[M](Q) ↔ ConvexLipschitzOn Q M f)

#check (@_root_.ConvexLipschitzOn.convexOn :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {Q : Set E} {M : NNReal} {f : E → ℝ},
    f ∈ 𝓕⁰⁰[M](Q) → ConvexOn ℝ Q f)

#check (@_root_.ConvexLipschitzOn.lipschitzOnWith :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {Q : Set E} {M : NNReal} {f : E → ℝ},
    f ∈ 𝓕⁰⁰[M](Q) → LipschitzOnWith M f Q)

#check (@_root_.ConvexLipschitzOn.convex :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {Q : Set E} {M : NNReal} {f : E → ℝ},
    f ∈ 𝓕⁰⁰[M](Q) → Convex ℝ Q)

#check (@_root_.ConvexLipschitzOn.mem_F00 :
  ∀ {E : Type u} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {Q : Set E} {M : NNReal} {f : E → ℝ},
    ConvexOn ℝ Q f → LipschitzOnWith M f Q → f ∈ 𝓕⁰⁰[M](Q))
