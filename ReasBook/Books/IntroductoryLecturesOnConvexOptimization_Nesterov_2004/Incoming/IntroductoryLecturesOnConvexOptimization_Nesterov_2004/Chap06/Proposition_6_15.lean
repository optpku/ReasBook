/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_32
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_5
import ReasLib.Analysis.Matrix.OperatorNorm.Dual
import ReasLib.Optimization.Duality.SmoothingGapBounds

open InnerProductSpace
open scoped SeminormOperatorNorm

universe u v

/- The supremum of the maximal absolute row pairing over the ℓ₁ unit ball equals
the largest absolute entry of the matrix. -/
#check (_root_.Matrix.l1_rowPairing_sSup_eq_maxAbsEntry :
  ∀ {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ),
    sSup ((fun x : EuclideanSpace ℝ (Fin (n : ℕ)) ↦
      Finset.univ.sup fun j ↦ Real.nnabs (dotProduct (A j) (WithLp.ofLp x))) ''
      {x | EuclideanSpace.l1Seminorm (n : ℕ) x ≤ 1}) =
      (Finset.univ : Finset (Fin (m : ℕ))).sup (fun j ↦
        (Finset.univ : Finset (Fin (n : ℕ))).sup fun i ↦ Real.nnabs (A j i)))

/- The canonical ℓ₁-to-ℓ∞ operator norm of a real matrix is the largest absolute value
of its entries. -/
#check (_root_.Matrix.l1ToLinfty_operatorNorm_eq_maxAbsEntry :
  ∀ {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ),
    ‖(toDual ℝ (EuclideanSpace ℝ (Fin (m : ℕ)))).toLinearMap.comp A.toEuclideanLin‖[
      EuclideanSpace.l1Seminorm (n : ℕ) ⇀ EuclideanSpace.l1Seminorm (m : ℕ),*] =
      (↑(Finset.univ.sup fun j ↦ Finset.univ.sup fun i ↦ Real.nnabs (A j i)) : ℝ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_15.lean
Proposition 6.15 [Chapter6_1.json:39]. If the entropy-distance matrix-game gap estimate
is written with the canonical ℓ₁-to-ℓ∞ operator norm of `A`, the same estimate holds
with the largest absolute matrix entry.
-/
#check (_root_.ReasLib.Optimization.Duality.entropyGap_mem_Icc_of_l1_norm_bound :
  ∀ {m n : ℕ+}
    {X : Type u} {U : Type v}
    (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
    (f : X → ℝ) (φ : U → ℝ) (xHat : X) (uHat : U) (N : ℕ+),
    0 ≤ f xHat - φ uHat →
    (f xHat - φ uHat ≤
        ((4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ))) /
            Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          ‖(toDual ℝ (EuclideanSpace ℝ (Fin (m : ℕ)))).toLinearMap.comp A.toEuclideanLin‖[
            EuclideanSpace.l1Seminorm (n : ℕ) ⇀ EuclideanSpace.l1Seminorm (m : ℕ),*]) →
    f xHat - φ uHat ∈
      Set.Icc 0
        (((4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ))) /
            Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          ↑((Finset.univ : Finset (Fin (m : ℕ))).sup fun j ↦
            (Finset.univ : Finset (Fin (n : ℕ))).sup fun i ↦ Real.nnabs (A j i))))
