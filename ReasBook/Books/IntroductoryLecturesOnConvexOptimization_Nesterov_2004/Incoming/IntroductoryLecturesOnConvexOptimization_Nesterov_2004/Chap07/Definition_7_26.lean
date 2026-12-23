/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import ReasLib.Analysis.Convex.Ellipsoid.Radius

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_26.lean
Definition 7.26. The ellipsoid `W_r(v, G)` consists of the points `s` in `ℝⁿ` satisfying
`√⟪G⁻¹ (s - v), s - v⟫ ≤ r`. For positive-definite `G`, this is the bound by `r` on the
`G`-dual distance from `v` to `s`. The centered ellipsoid `W_r(G)` takes `v = 0`, and at
radius one the two sets agree with the corresponding affine ellipsoids `E(G, v)` and `E(G, 0)`.
-/
#check (@_root_.matrixEllipsoid :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    Set (EuclideanSpace ℝ (Fin n)))

#check (@_root_.centeredMatrixEllipsoid :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : ℝ), Set (EuclideanSpace ℝ (Fin n)))

#check (@_root_.mem_matrixEllipsoid_iff :
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {v s : EuclideanSpace ℝ (Fin n)} {r : ℝ},
    s ∈ W[r](v, G) ↔ Real.sqrt (inner ℝ ((toEuclideanLin G⁻¹) (s - v)) (s - v)) ≤ r)

#check (@_root_.mem_centeredMatrixEllipsoid_iff :
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)} {r : ℝ},
    s ∈ W[r](G) ↔ Real.sqrt (inner ℝ ((toEuclideanLin G⁻¹) s) s) ≤ r)

#check (@_root_.matrixEllipsoid_one_eq_affineEllipsoid :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
    W[1](v, G) = E(G, v))

#check (@_root_.centeredMatrixEllipsoid_one_eq_affineEllipsoid :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ), W[1](G) = E(G, 0))

#check (@_root_.mem_matrixEllipsoid_iff_dualNorm_le :
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {v s : EuclideanSpace ℝ (Fin n)}
    {r : ℝ}, s ∈ W[r](v, G) ↔ ‖s - v‖[⟨G, hG⟩,*] ≤ r)

#check (@_root_.mem_centeredMatrixEllipsoid_iff_dualNorm_le :
  ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {s : EuclideanSpace ℝ (Fin n)}
    {r : ℝ}, s ∈ W[r](G) ↔ ‖s‖[⟨G, hG⟩,*] ≤ r)
