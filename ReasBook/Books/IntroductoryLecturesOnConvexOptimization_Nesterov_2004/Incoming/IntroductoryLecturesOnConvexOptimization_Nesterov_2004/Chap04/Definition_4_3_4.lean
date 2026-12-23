/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5

import ReasLib.Analysis.Seminorm.BilinearForm

open Module LinearMap

universe u

namespace LinearMap.BilinForm

namespace BInducedNorm

/- Source-facing Lean notation for the primal norm induced by the positive-definite quadratic data
of `B`. -/
scoped notation:max "‖" x "‖[" B " | " hPos "]" =>
  LinearMap.BilinForm.primalSeminorm B hPos x

/- Instance-driven shorthand for the primal norm when positive-definiteness is already available
as a local `Fact` instance. -/
scoped notation:max "‖" x "‖[" B "]" =>
  LinearMap.BilinForm.primalSeminorm B Fact.out x

end BInducedNorm

namespace BInducedNorm

/- Source-facing Lean notation for the bilinear-form dual norm, written so it applies both to
linear dual vectors and to continuous dual vectors via the canonical coercion to `Module.Dual`. -/
scoped notation:max "‖" g "‖*[" B " | " hPos "]" =>
  LinearMap.BilinForm.dualNorm B hPos ((g : _ →ₗ[ℝ] ℝ))

/- Instance-driven shorthand for the bilinear-form dual norm when positive-definiteness is already
available as a local `Fact` instance. -/
scoped notation:max "‖" g "‖[" B ",*]" =>
  LinearMap.BilinForm.dualNorm B Fact.out ((g : _ →ₗ[ℝ] ℝ))

end BInducedNorm

end LinearMap.BilinForm

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_3_4.lean
Definition 4.3.4. The positive-definite quadratic data of a real bilinear form
induce a primal seminorm by taking the square root of the diagonal. In finite
dimension the induced dual norm is the support value of the primal unit ball
on algebraic covectors. The inverse pairing uses the original bilinear form,
and symmetry is required for the square-root inverse-pairing formula. -/
#check (_root_.LinearMap.BilinForm.dualNorm :
  [FiniteDimensional ℝ E] → (B : LinearMap.BilinForm ℝ E) →
    B.toQuadraticMap.PosDef → Dual ℝ E → ℝ)

#check (_root_.LinearMap.BilinForm.primalSeminorm :
  (B : LinearMap.BilinForm ℝ E) → B.toQuadraticMap.PosDef → Seminorm ℝ E)

#check (_root_.LinearMap.BilinForm.primalSeminorm_apply :
  ∀ (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef) (x : E),
    B.primalSeminorm hPos x = Real.sqrt (B x x))

#check (_root_.LinearMap.BilinForm.primalSeminorm_isNorm :
  ∀ (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef),
    Seminorm.IsNorm (B.primalSeminorm hPos))

#check (_root_.LinearMap.BilinForm.nondegenerate_of_posDef :
  ∀ (B : LinearMap.BilinForm ℝ E), B.toQuadraticMap.PosDef → B.Nondegenerate)

#check (_root_.LinearMap.BilinForm.dualNorm_eq_sSup_primalUnitBall :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef)
    (g : Dual ℝ E),
    B.dualNorm hPos g = sSup ((fun x : E ↦ g x) '' {x | B.primalSeminorm hPos x ≤ 1}))

#check (_root_.LinearMap.BilinForm.dualPreimage :
  [FiniteDimensional ℝ E] → (B : LinearMap.BilinForm ℝ E) → B.toQuadraticMap.PosDef → Dual ℝ E → E)

#check (_root_.LinearMap.BilinForm.dualPreimage_apply :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef)
    (g : Dual ℝ E) (x : E), B (B.dualPreimage hPos g) x = g x)

#check (_root_.LinearMap.BilinForm.dualNorm_apply :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E), B.IsSymm →
    ∀ (hPos : B.toQuadraticMap.PosDef) (g : Dual ℝ E),
      B.dualNorm hPos g = Real.sqrt (g (B.dualPreimage hPos g)))

end

section

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

#check (_root_.LinearMap.BilinForm.seminormDualNorm_eq_dualNorm_toDual :
  ∀ [FiniteDimensional ℝ F] (B : LinearMap.BilinForm ℝ F) (hPos : B.toQuadraticMap.PosDef) (x : F),
    Seminorm.dualNorm (B.primalSeminorm hPos) x =
      B.dualNorm hPos (InnerProductSpace.toDual ℝ F x).toLinearMap)

end
