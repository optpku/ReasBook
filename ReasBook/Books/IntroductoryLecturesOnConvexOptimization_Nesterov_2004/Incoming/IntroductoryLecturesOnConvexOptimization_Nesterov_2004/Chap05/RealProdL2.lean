/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.InnerProductSpace.ProdL2

public section

noncomputable section

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/RealProdL2.lean: bridge -/
/-! L² structures on the raw product coordinate models used by this chapter. -/

/- Chapter 5 repeatedly uses the raw product types `(ℝ × ℝ)` and `((ℝ × ℝ) × ℝ)` as concrete
coordinate models for planar and lifted power-cone slices, but the self-concordance owners act in
the Euclidean `L²` ambient structure. Mathlib provides that ambient structure on
`WithLp 2 (E × F)`, while these source-facing files keep the raw product types. This helper owns
the reusable local-instance bridge from the raw products to the corresponding `WithLp 2` `L²`
structures, so neighboring theorem files can activate one shared setup instead of repeating
ad hoc instance blocks. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/RealProdL2.lean: bridge -/
/-! Transported L² structures for the chapter coordinate products. -/
namespace Chap05RealProdL2

noncomputable local instance instSeminormedAddCommGroupRealProd :
    SeminormedAddCommGroup (ℝ × ℝ) :=
  L2Prod.seminormedAddCommGroupToProd ℝ ℝ

noncomputable local instance instNormedAddCommGroupRealProd : NormedAddCommGroup (ℝ × ℝ) :=
  L2Prod.normedAddCommGroupToProd ℝ ℝ

-- Local instance justification (instance diamond): this source bridge intentionally overrides the ordinary product norm.
noncomputable local instance instNormedSpaceRealProd : NormedSpace ℝ (ℝ × ℝ) := by
  -- Local instance justification (defeq pin): pin the transported norm used by the shared constructor.
  letI : SeminormedAddCommGroup (ℝ × ℝ) := L2Prod.seminormedAddCommGroupToProd ℝ ℝ
  exact L2Prod.normedSpaceToProd ℝ ℝ ℝ

-- Local instance justification (instance diamond): retain the explicitly activated raw-product inner product.
noncomputable local instance instInnerProductSpaceRealProd : InnerProductSpace ℝ (ℝ × ℝ) :=
  L2Prod.innerProductSpaceToProd ℝ ℝ

-- Local instance justification (instance diamond): retain the explicitly activated transported completeness.
noncomputable local instance instCompleteSpaceRealProd : CompleteSpace (ℝ × ℝ) :=
  L2Prod.completeSpaceToProd ℝ ℝ

noncomputable local instance instSeminormedAddCommGroupRealProdProd :
    SeminormedAddCommGroup ((ℝ × ℝ) × ℝ) :=
  L2Prod.seminormedAddCommGroupToProd (ℝ × ℝ) ℝ

noncomputable local instance instNormedAddCommGroupRealProdProd :
    NormedAddCommGroup ((ℝ × ℝ) × ℝ) :=
  L2Prod.normedAddCommGroupToProd (ℝ × ℝ) ℝ

-- Local instance justification (instance diamond): this source bridge intentionally overrides the ordinary nested-product norm.
noncomputable local instance instNormedSpaceRealProdProd : NormedSpace ℝ ((ℝ × ℝ) × ℝ) := by
  -- Local instance justification (defeq pin): pin the transported norm used by the shared constructor.
  letI : SeminormedAddCommGroup ((ℝ × ℝ) × ℝ) :=
    L2Prod.seminormedAddCommGroupToProd (ℝ × ℝ) ℝ
  exact L2Prod.normedSpaceToProd (ℝ × ℝ) ℝ ℝ

noncomputable local instance instInnerProductSpaceRealProdProd :
    InnerProductSpace ℝ ((ℝ × ℝ) × ℝ) :=
  L2Prod.innerProductSpaceToProd (ℝ × ℝ) ℝ

-- Local instance justification (instance diamond): retain the explicitly activated nested transported completeness.
noncomputable local instance instCompleteSpaceRealProdProd :
    CompleteSpace ((ℝ × ℝ) × ℝ) :=
  L2Prod.completeSpaceToProd (ℝ × ℝ) ℝ

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/RealProdL2.lean: transported bridge -/
#check (Chap05RealProdL2.instInnerProductSpaceRealProd : InnerProductSpace ℝ (ℝ × ℝ))

end Chap05RealProdL2
