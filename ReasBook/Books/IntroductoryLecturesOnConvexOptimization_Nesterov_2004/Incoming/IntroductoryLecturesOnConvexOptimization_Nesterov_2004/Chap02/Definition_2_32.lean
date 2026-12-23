/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_3
import ReasLib.Analysis.Seminorm.OperatorNorm
import ReasLib.Analysis.Matrix.OperatorNorm.Dual

open InnerProductSpace
open scoped Matrix.Norms.L2Operator SeminormDualNorm SeminormOperatorNorm

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_32.lean
Definition 2.32. The induced operator norm from a separated source seminorm to the
dual norm of a separated target seminorm is the supremum over the closed source unit ball.
-/
#check (_root_.Seminorm.primalDualOperatorNorm :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm]
    (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [d.IsNorm],
    (E →ₗ[ℝ] StrongDual ℝ F) → ℝ)

#check (_root_.Seminorm.primalDualOperatorNorm_def :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Seminorm ℝ E) [p.IsNorm]
    (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [d.IsNorm]
    (A : E →ₗ[ℝ] StrongDual ℝ F),
      ‖A‖[p ⇀ d,*] =
      sSup ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}))

#check (_root_.Seminorm.primalDualOperatorNorm_eq_sSup_dualPairing :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Seminorm ℝ E) [p.IsNorm]
    (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [d.IsNorm]
    (A : E →ₗ[ℝ] StrongDual ℝ F),
      ‖A‖[p ⇀ d,*] =
      sSup ((fun xu : E × F ↦ A xu.1 xu.2) ''
        Set.prod {x | p x ≤ 1} {u | d u ≤ 1}))

#check (_root_.Seminorm.primalDualOperatorNorm_toDual_eq_sSup_pairing :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Seminorm ℝ E) [p.IsNorm]
    (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [d.IsNorm]
    (A : E →ₗ[ℝ] F),
      ‖(toDual ℝ F).toLinearMap.comp A‖[p ⇀ d,*] =
      sSup ((fun xu : E × F ↦ inner ℝ (A xu.1) xu.2) ''
        Set.prod {x | p x ≤ 1} {u | d u ≤ 1}))

#check (_root_.Seminorm.primalDualOperatorNorm_normSeminorm_eq_opNorm :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] StrongDual ℝ F),
      ‖A‖[normSeminorm ℝ E ⇀ normSeminorm ℝ F,*] =
      ‖A.toContinuousLinearMap‖)

#check (_root_.Seminorm.primalDualOperatorNorm_toDual_normSeminorm_eq_opNorm :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F),
      ‖(toDual ℝ F).toLinearMap.comp A‖[normSeminorm ℝ E ⇀ normSeminorm ℝ F,*] =
      ‖A.toContinuousLinearMap‖)

#check (_root_.Matrix.toEuclideanLin_toDual_primalDualOperatorNorm_eq_opNorm :
  ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
      ‖(toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.comp A.toEuclideanLin‖[
        normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) ⇀
          normSeminorm ℝ (EuclideanSpace ℝ (Fin m)),*] =
      ‖A.toEuclideanLin.toContinuousLinearMap‖)

#check (_root_.Matrix.toEuclideanLin_toDual_primalDualOperatorNorm_eq_l2_opNorm :
  ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
      ‖(toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.comp A.toEuclideanLin‖[
        normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) ⇀
          normSeminorm ℝ (EuclideanSpace ℝ (Fin m)),*] =
      ‖A‖)
