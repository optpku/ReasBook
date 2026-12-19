/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_4
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Optimization.Optimality.NonsmoothStationarity

open scoped ClarkeDifferential

universe u

section

variable {X : Type u} [NormedAddCommGroup X]

/- A global Lipschitz condition on `f` yields the local Lipschitz hypothesis required by the
Chapter 14 Clarke differential at every point. -/
#check (_root_.locallyLipschitzAt_of_lipschitzOnWith_univ :
    ∀ (f : X → ℝ) (x : X) {K : NNReal} (h_lipschitz : LipschitzOnWith K f Set.univ),
      LocallyLipschitzAt f x)

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- Chapter 14 presents the Clarke stationarity API in `Definition_14_1_extra_4`.
For the unconstrained problem `min_{x ∈ X} f x`, every global minimizer is Clarke
stationary once `f` is locally Lipschitz at the minimizer. -/
#check (_root_.isClarkeStationaryPoint_of_isMinOn_univ :
    ∀ (f : X → ℝ) {xStar : X}
    (h_min : IsMinOn f Set.univ xStar)
    (h_local : LocallyLipschitzAt f xStar), IsClarkeStationaryPoint f xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_2_extra_1.lean
Chapter14 Definition 14.2-extra-1: for the unconstrained problem `min_{x ∈ X} f x` on a
normed space, if `xStar` is a solution and `f` is locally Lipschitz at `xStar`, then the zero
functional belongs to the canonical whole-space Clarke differential `(∂ᶜ f) xStar`. -/
#check (_root_.zero_mem_clarkeDifferential_of_isMinOn_univ :
    ∀ (f : X → ℝ) {xStar : X}
    (h_min : IsMinOn f Set.univ xStar)
    (h_local : LocallyLipschitzAt f xStar), (0 : StrongDual ℝ X) ∈ (∂ᶜ f) xStar)

end
