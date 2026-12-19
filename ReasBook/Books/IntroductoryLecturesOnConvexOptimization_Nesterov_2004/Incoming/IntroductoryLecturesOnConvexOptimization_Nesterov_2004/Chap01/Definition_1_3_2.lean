/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

noncomputable section

namespace EuclideanSpace

/-- The coordinate `ℓ∞` seminorm on `ℝⁿ`, obtained by pulling back the ordinary sup norm
on `Fin n → ℝ` along the Euclidean coordinate linear equivalence. -/
abbrev linftySeminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  coordinateLinftySeminorm

/-- The textbook `ℓ∞` norm on `ℝⁿ` evaluates the coordinate `ℓ∞` seminorm. -/
abbrev linftyNorm (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  EuclideanSpace.lInfNorm

end EuclideanSpace

namespace NesterovInfinity
scoped notation "‖" x "‖∞" => EuclideanSpace.linftyNorm _ x
end NesterovInfinity

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_3_2.lean
The textbook `ℓ∞` norm on `ℝⁿ` is the sup norm of the coordinate function obtained
via `EuclideanSpace.equiv`. It agrees with the `WithLp ⊤` norm and with the finite
supremum of the nonnegative coordinate norms. The origin-centered closed ball
`EuclideanSpace.linftyClosedBall r` consists of the vectors with `‖x‖∞ ≤ r`. -/
#check (_root_.EuclideanSpace.linftyNorm : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ)
