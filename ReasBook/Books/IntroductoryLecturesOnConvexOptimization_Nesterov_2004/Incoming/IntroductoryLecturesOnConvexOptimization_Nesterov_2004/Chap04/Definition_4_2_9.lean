/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_6
import ReasLib.Analysis.Normed.PrimalPower

universe u

open LinearMap (BilinForm)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_9.lean
Definition 4.2.9 gives the degree-`p` power function centered at `x₀` in the `B`-induced geometry.
The positive-definite quadratic map of `B` gives the norm `‖x‖[B] = √(B x x)`, realized as the
ambient norm on `LinearMap.BilinForm.PrimalSpace B`. The function specializes the centered
`powerDistance` from Text 4.2.6 to this carrier and has value `(1 / p) * ‖x - x₀‖[B]^p`.
-/
#check (@_root_.powerFunction : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
  (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef], ℝ →
    BilinForm.PrimalSpace B → BilinForm.PrimalSpace B → ℝ)

#check (@_root_.powerFunction_apply : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
  (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] (p : ℝ)
  (x0 x : BilinForm.PrimalSpace B),
    powerFunction B p x0 x = (1 / p) * Real.rpow ‖x - x0‖ p)

#check (@_root_.LinearMap.BilinForm.PrimalSpace :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], BilinForm ℝ E → Type u)

#check (@_root_.LinearMap.BilinForm.primalAddGroupNorm :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef], AddGroupNorm (BilinForm.PrimalSpace B))

#check (@_root_.LinearMap.BilinForm.instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef], NormedAddCommGroup (BilinForm.PrimalSpace B))

#check (@_root_.LinearMap.BilinForm.instNormedSpaceRealPrimalSpace :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef], NormedSpace ℝ (BilinForm.PrimalSpace B))

#check (@_root_.LinearMap.BilinForm.primalSpace_norm_eq_bInducedNorm :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] (x : BilinForm.PrimalSpace B),
      ‖x‖ = B.primalSeminorm Fact.out x)
