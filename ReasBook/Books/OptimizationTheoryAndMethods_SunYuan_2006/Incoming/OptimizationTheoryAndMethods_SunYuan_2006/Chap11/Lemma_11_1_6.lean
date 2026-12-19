/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Lemma_11_1_6
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter11Lemma1116
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-080-L74
recall _root_.liminf_gradientNorm_pos_of_summable_cos_angle_sq_of_strongConvex (f : Point → ℝ) (m : ℝ) (x d : ℕ → Point) (α : ℕ → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_alpha_pos : ∀ k : ℕ, 0 < α k)
    (h_objectiveDecrease : ∀ k : ℕ, f (x (k + 1)) ≤ f (x k))
    (h_descent : ∀ k : ℕ, IsDescentDirectionAt f (x k) (d k))
    (h_summable :
      Summable
        (fun k : ℕ ↦
          (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k)))) ^ (2 : ℕ))) :
    0 < liminf (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop

end Chapter11Lemma1116
end
