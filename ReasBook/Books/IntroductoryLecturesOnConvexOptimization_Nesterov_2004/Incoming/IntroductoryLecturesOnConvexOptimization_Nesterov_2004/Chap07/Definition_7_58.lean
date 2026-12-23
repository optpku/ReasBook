/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Optimization.Algorithms.Subgradient.Barrier

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_58.lean
Definition 7.58 gives the class `𝓑_M(P)` of real-valued objectives admitting, at each
`x ∈ P₀`, a constrained subgradient over `P` with pointwise dual norm at most `M`.
The barrier subgradient scheme uses the unit step sequence `λₖ` and the schedule
`βₖ = M (1 + √(k / ν))` for `k ≥ 1`, with `β₀ = β₁`. -/
#check (@_root_.barrierSubgradientClass :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Set E → ∀ (P0 : Set E) (pointNorm : P0 → Seminorm ℝ E),
      (∀ x : P0, Seminorm.IsNorm (pointNorm x)) → NNReal → Set (E → ℝ))

#check (@_root_.mem_barrierSubgradientClass_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P P0 : Set E} {pointNorm : P0 → Seminorm ℝ E}
    {hpointNorm : ∀ x : P0, Seminorm.IsNorm (pointNorm x)} {M : NNReal} {f : E → ℝ},
    f ∈ barrierSubgradientClass P P0 pointNorm hpointNorm M ↔
      ∀ x : P0, ∃ g : E,
        g ∈ ∂[P] (fun y ↦ (f y : WithTop ℝ)) (x) ∧
          @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x) g ≤ (M : ℝ))

#check (_root_.barrierSubgradientLambda : ℕ → ℝ)

#check (_root_.barrierSubgradientLambda_apply :
  ∀ k : ℕ, barrierSubgradientLambda k = 1)

#check (_root_.barrierSubgradientBeta :
  NNReal → {ν : ℝ // 0 < ν} → ℕ → ℝ)

#check (_root_.barrierSubgradientBeta_zero_eq_one :
  ∀ (M : NNReal) (ν : {ν : ℝ // 0 < ν}),
    barrierSubgradientBeta M ν 0 = barrierSubgradientBeta M ν 1)

#check (@_root_.barrierSubgradientBeta_of_one_le :
  ∀ (M : NNReal) (ν : {ν : ℝ // 0 < ν}) {k : ℕ},
    1 ≤ k → barrierSubgradientBeta M ν k = (M : ℝ) * (1 + Real.sqrt ((k : ℝ) / (ν : ℝ))))
