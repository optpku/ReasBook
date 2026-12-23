/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_14
import ReasLib.Optimization.Algorithms.Subgradient.Barrier

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_16.lean
Algorithm 7.16 specifies an uncertain-environment barrier subgradient run over a finite horizon
`N`. The payoff family is indexed by `Fin N`, with each payoff differentiable and strictly
positive on `P`. The feasible trace is indexed by `Fin (N + 1)` and starts at the prescribed
point `x0 : P`.

At stage `k : Fin N`, the successor maximizes an objective over `P` that averages the
relative-gradient linear gains from the payoff and iterate history through `k` (the initial
segment `Finset.Iic k`) and subtracts the barrier penalty weight times `F x - F x0`.
Self-concordance of `F` is used in later theorems about barrier geometry. The feasible subtype
records membership of the initial point and every iterate, and
`FiniteBarrierSubgradientMethod.iterateValue` gives the same finite trace in the ambient space.
-/
#check (_root_.FiniteBarrierSubgradientMethod :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : Set E), (E → ℝ) → NNRealˣ → ∀ (N : ℕ), (Fin N → E → ℝ) → P → Type u)
