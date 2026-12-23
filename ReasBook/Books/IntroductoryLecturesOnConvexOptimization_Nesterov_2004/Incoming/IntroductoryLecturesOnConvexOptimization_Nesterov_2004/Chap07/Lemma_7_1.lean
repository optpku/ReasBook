/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_7

import ReasLib.Analysis.Convex.SupportFunction.Asphericity
import ReasLib.Analysis.Seminorm.RowPullback

open scoped BigOperators SupportFunction

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} (a : Fin m → E)

/-- On a finite range, the real value of the textbook support function is the supremum
of the inner products `⟪aᵢ, x⟫`. -/
theorem supportFunction_range_toReal_eq_sSup_inner (x : E) :
    (ξ[Set.range a] x).toReal = sSup (Set.range fun i : Fin m ↦ inner ℝ (a i) x) :=
  SupportFunction.support_function_primal_range_toReal_eq_sSup_inner a x

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_1.lean
Lemma 7.1. A spanning family of at least two rows with zero sum gives a norm by Euclidean
pullback. The subdifferential at zero of the real support function lies between the
dual closed balls of radii `1 / √(m (m - 1))` and `1`.
-/
#check (@_root_.SupportFunction.range_toReal_isNorm_and_asphericity :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (a : Fin m → E),
    2 ≤ m → Submodule.span ℝ (Set.range a) = ⊤ → (∑ i : Fin m, a i = 0) →
    let p : Seminorm ℝ E :=
      Seminorm.comp
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
        (((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap).comp
          (LinearMap.pi fun i ↦ (innerSL ℝ (a i)).toLinearMap))
    Seminorm.IsNorm p ∧
      SatisfiesAsphericityCondition
        (fun x ↦ (ξ[Set.range a] x).toReal)
        p
        (1 / Real.sqrt ((m : ℝ) * (m - 1 : ℝ))) 1)
