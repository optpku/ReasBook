/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.RealProdL2

-- Local instance justification (instance diamond): the ordinary product seminorm competes with the transported L² seminorm on the raw pair used by synthesis.
attribute [local instance 10000] Chap05RealProdL2.instSeminormedAddCommGroupRealProd
  Chap05RealProdL2.instNormedAddCommGroupRealProd
  Chap05RealProdL2.instNormedSpaceRealProd
  Chap05RealProdL2.instInnerProductSpaceRealProd
  Chap05RealProdL2.instCompleteSpaceRealProd

-- Local instance justification (instance diamond): the ordinary product seminorm competes with the transported L² seminorm on the raw left-nested triple used by synthesis.
attribute [local instance 10000] Chap05RealProdL2.instSeminormedAddCommGroupRealProdProd
  Chap05RealProdL2.instNormedAddCommGroupRealProdProd
  Chap05RealProdL2.instNormedSpaceRealProdProd
  Chap05RealProdL2.instInnerProductSpaceRealProdProd
  Chap05RealProdL2.instCompleteSpaceRealProdProd

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/tmpcheckdyvS.lean -/
#check (_root_.Chap05RealProdL2.instInnerProductSpaceRealProdProd :
  @InnerProductSpace ℝ ((ℝ × ℝ) × ℝ) _ Chap05RealProdL2.instSeminormedAddCommGroupRealProdProd)
#check (_root_.Chap05RealProdL2.instInnerProductSpaceRealProd :
  @InnerProductSpace ℝ (ℝ × ℝ) _ Chap05RealProdL2.instSeminormedAddCommGroupRealProd)

#synth InnerProductSpace ℝ ((ℝ × ℝ) × ℝ)
#synth InnerProductSpace ℝ (ℝ × ℝ)
