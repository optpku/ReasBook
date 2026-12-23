/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.LinearAlgebra.AffineMap

/- Definition 7.82 lies in the chapter's affine-preimage / feasible-set pullback domain.

Mandatory domain-style sampling before refinement:
- `Set.preimage`, the canonical owner for inverse-image subsets;
- `LinearMap.toAffineMap`, the owner bridge from a linear map to an affine map;
- `AffineMap.const`, the canonical translation owner;
- `ClosedConvexOn.comp_linearMap_add` in `Chap03/Theorem_3_1_6`, the nearby chapter bridge that
  already packages `x ↦ A x + b` as an affine map instead of keeping a parallel set owner.

Best owner abstraction:
- `Set.preimage` along the affine map
  `A.toEuclideanLin.toAffineMap +ᵥ AffineMap.const ℝ (EuclideanSpace ℝ (Fin m)) b`.

Primitive data:
- the matrix `A`;
- the translation vector `b`;
- the target set `Qx`.

Derived API:
- the source-facing matrix-and-shift specialization of the preimage set;
- the atomic membership bridge `mem_preimage_linearMap_add_iff`.

Source/core/bridge triage:
- source-facing: Definition 7.82's set `Q_y` cut out by the condition `A y + b ∈ Q_x`;
- core/canonical: `Set.preimage`;
- bridge/view: the matrix specialization via `Matrix.toEuclideanLin`, `LinearMap.toAffineMap`,
  and `AffineMap.const`.

This item is exactly the inverse image of `Qx` under the affine map `y ↦ A y + b`.
The numbered item checks the canonical preimage surface and its membership computation.
-/

variable {n m : ℕ}
variable (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
  (Qx : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin m))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_82.lean:
Definition 7.82: the associated set `Q_y` is the affine preimage of `Q_x` under
`y ↦ A y + b`. -/
#check (_root_.Set.preimage
  (A.toEuclideanLin.toAffineMap +ᵥ AffineMap.const ℝ (EuclideanSpace ℝ (Fin m)) b) Qx :
  Set (EuclideanSpace ℝ (Fin m)))

/- Membership in the affine-map preimage of `Qx` is exactly the condition
`A y + b ∈ Qx`. -/
#check (_root_.mem_preimage_linearMap_add_iff (A := A.toEuclideanLin)
  (b := b) (Qx := Qx) (y := y) :
  y ∈ ((A.toEuclideanLin.toAffineMap +ᵥ AffineMap.const ℝ (EuclideanSpace ℝ (Fin m)) b) ⁻¹' Qx) ↔
    A.toEuclideanLin y + b ∈ Qx)
