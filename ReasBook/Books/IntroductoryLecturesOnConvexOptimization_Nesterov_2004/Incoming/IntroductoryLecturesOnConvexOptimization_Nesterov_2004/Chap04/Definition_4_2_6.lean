/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_4

open Module LinearMap

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_6.lean
Definition 4.2.6: for a positive-definite self-adjoint operator, the primal norm on `E` has
value `⟪Bh, h⟫^(1/2)` at `h`. The bilinear-form construction uses only
the positive-definite quadratic data `B.toQuadraticMap`. -/
#check (_root_.LinearMap.BilinForm.primalSeminorm :
  (B : LinearMap.BilinForm ℝ E) → B.toQuadraticMap.PosDef → Seminorm ℝ E)

#check (_root_.LinearMap.BilinForm.primalSeminorm_apply :
  ∀ (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef) (x : E),
    B.primalSeminorm hPos x = Real.sqrt (B x x))

/- As for the Chapter 2 construction `Seminorm.dualNorm`, the dual norm here is a
support value. In finite dimension it is the real supremum of the covector's values
on the closed primal unit ball. -/
#check (_root_.LinearMap.BilinForm.dualNorm :
  [FiniteDimensional ℝ E] → (B : LinearMap.BilinForm ℝ E) →
    B.toQuadraticMap.PosDef → Dual ℝ E → ℝ)

#check (_root_.LinearMap.BilinForm.dualNorm_eq_sSup_primalUnitBall :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef)
    (g : Dual ℝ E),
    B.dualNorm hPos g = sSup ((fun x : E ↦ g x) '' {x | B.primalSeminorm hPos x ≤ 1}))

/- Under symmetry, the dual norm is also given by the inverse pairing under `B.toDual`. -/
#check (_root_.LinearMap.BilinForm.dualNorm_apply :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hSymm : B.IsSymm)
    (hPos : B.toQuadraticMap.PosDef) (g : Dual ℝ E),
    B.dualNorm hPos g = Real.sqrt (g (B.dualPreimage hPos g)))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The inverse-pairing and support formulas apply to continuous functionals
through their underlying linear maps. -/
#check (_root_.LinearMap.BilinForm.dualNorm_apply_strongDual :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hSymm : B.IsSymm)
    (hPos : B.toQuadraticMap.PosDef) (s : StrongDual ℝ E),
    B.dualNorm hPos s.toLinearMap = Real.sqrt (s (B.dualPreimage hPos s.toLinearMap)))

#check (_root_.LinearMap.BilinForm.dualNorm_eq_sSup_primalUnitBall_strongDual :
  ∀ [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hPos : B.toQuadraticMap.PosDef)
    (s : StrongDual ℝ E),
    B.dualNorm hPos s.toLinearMap =
      sSup ((fun x : E ↦ s x) '' {x | B.primalSeminorm hPos x ≤ 1}))

end
