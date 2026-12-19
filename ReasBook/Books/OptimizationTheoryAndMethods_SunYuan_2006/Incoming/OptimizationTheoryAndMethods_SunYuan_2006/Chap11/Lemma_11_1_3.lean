/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Lemma_11_1_3
import Mathlib.Tactic.Recall

noncomputable section
section Chapter11Lemma113
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-079-L101
recall _root_.exactLineSearch_decrease_or_boundaryDecrease_of_feasibleDirection (f : Point → ℝ) (X : Set Point) (x d : Point) (M αStar : ℝ)
    (hd : d ∈ feasibleDirections x X)
    (hM : IsFeasibleDirectionHessianRayMaximum f x d M)
    (hM_pos : 0 < M)
    (hαStar_mem : αStar ∈ feasibleDirectionStepSet X x d)
    (hαStar :
      IsMinOn (fun α : ℝ ↦ f (x + α • d))
        (feasibleDirectionStepSet X x d) αStar) :
    f x - f (x + αStar • d) ≥
        (1 / (2 * M)) * (inner ℝ d (gradient f x) / ‖d‖) ^ (2 : ℕ) ∨
      f x - f (x + αStar • d) ≥
        -((Metric.infDist x Xᶜ) / (2 * ‖d‖)) * inner ℝ d (gradient f x)

end Chapter11Lemma113
end
