/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_6

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_4.lean
The support-function formula for the `B`-dual norm takes the supremum of the covector `s`
over the primal `B`-unit ball. It agrees with the coordinate-free expression
`⟨s, B⁻¹ s⟩^(1/2)`, where `B⁻¹ s` is the preimage of `s` under the finite-dimensional
equivalence `B.toDual` induced by the symmetric positive-definite bilinear form `B`.
-/
#check (_root_.LinearMap.BilinForm.dualNorm_apply :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hSymm : B.IsSymm) (hPos : B.toQuadraticMap.PosDef)
    (s : Module.Dual ℝ E),
    sSup ((fun x : E ↦ s x) '' {x | B.primalSeminorm hPos x ≤ 1}) =
      Real.sqrt (s (B.dualPreimage hPos s)))
