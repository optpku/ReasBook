/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.LinearAlgebra.Dual.Basis
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

open Module
open scoped Matrix

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_2.lean
In basis and dual-basis coordinates, the duality pairing is the standard dot product.
Expanding `x` by `Basis.sum_equivFun` and applying `s` gives the sum of the basis
evaluations `s (B i)` times the corresponding coordinates `B.equivFun x i`.
-/
#check (_root_.Module.dualPairing_eq_basis_dotProduct :
  ∀ {R : Type v} {ι : Type w} {E : Type u}
    [CommSemiring R] [Fintype ι] [AddCommMonoid E] [Module R E]
    (B : Basis ι R E) (s : Dual R E) (x : E),
    Module.dualPairing R E s x = (fun i ↦ s (B i)) ⬝ᵥ B.equivFun x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_2.lean
Text 4.2.2 identifies the duality pairing with the Euclidean inner product of
the coordinate vectors `B* s` and `B⁻¹ x`. By `Basis.dualBasis_equivFun`, the
coordinates of `s` in the dual basis are its evaluations on `B`. Transporting
both coordinate functions from `Fin n → ℝ` along `EuclideanSpace.equiv.symm`
identifies the sum of coordinatewise products with this inner product.
-/
#check (_root_.Module.dualPairing_eq_basis_inner :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (B : Basis (Fin n) ℝ E) (s : Dual ℝ E) (x : E),
    Module.dualPairing ℝ E s x =
      inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.equivFun x)))
