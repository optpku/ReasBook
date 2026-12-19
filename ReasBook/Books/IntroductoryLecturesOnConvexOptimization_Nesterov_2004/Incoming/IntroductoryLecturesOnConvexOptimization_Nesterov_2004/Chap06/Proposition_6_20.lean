/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.FiniteAffineMax

open scoped BigOperators

universe v

#check (_root_.ReasLib.Analysis.Convex.signedRowScore :
  ∀ {m : ℕ+} {n : ℕ},
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ) →
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) →
    (x : EuclideanSpace ℝ (Fin n)) →
    (Fin (m : ℕ) ⊕ Fin (m : ℕ)) → ℝ)

#check (_root_.ReasLib.Analysis.Convex.sup'_abs_row_eq_sup'_signedRowScore :
  ∀ {m : ℕ+} {n : ℕ},
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ) →
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) →
    (x : EuclideanSpace ℝ (Fin n)) →
    Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ |dotProduct (A j) x| - b j) =
      Finset.univ.sup' Finset.univ_nonempty (_root_.ReasLib.Analysis.Convex.signedRowScore A b x))

#check (_root_.ReasLib.Analysis.Convex.sup'_eq_sSup_stdSimplex_weighted_sum :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι], (f : ι → ℝ) →
    Finset.univ.sup' Finset.univ_nonempty f =
      sSup (Set.range fun u : Convexity.StdSimplex ℝ ι ↦ ∑ i, u.weights i * f i))

#check (_root_.ReasLib.Analysis.Convex.signedRowScore_weighted_sum_eq_dotProduct_sub :
  ∀ {m : ℕ+} {n : ℕ},
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ) →
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) →
    (x : EuclideanSpace ℝ (Fin n)) →
    (u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ))) →
    ∑ k, u.weights k * _root_.ReasLib.Analysis.Convex.signedRowScore A b x k =
      dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
        dotProduct (Sum.elim b b) u.weights)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_20.lean
Nesterov, Proposition 6.20. Stack the row matrix as `Matrix.fromRows A (-A)` and
duplicate the offset as `Sum.elim b b`. Both signed branches subtract the same
offset, so their rowwise maximum is `|dotProduct (A j) x| - b j`. The finite
maximum equals the supremum of the resulting affine functional on the standard
simplex over the doubled row index.
-/
#check (_root_.ReasLib.Analysis.Convex.sup'_abs_row_eq_sSup_signed_simplex :
  ∀ {m : ℕ+} {n : ℕ},
    (A : Matrix (Fin (m : ℕ)) (Fin n) ℝ) →
    (b : EuclideanSpace ℝ (Fin (m : ℕ))) →
    (x : EuclideanSpace ℝ (Fin n)) →
    Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ |dotProduct (A j) x| - b j) =
      sSup (Set.range fun u : Convexity.StdSimplex ℝ (Fin (m : ℕ) ⊕ Fin (m : ℕ)) ↦
        dotProduct ((Matrix.fromRows A (-A)).mulVec x) u.weights -
          dotProduct (Sum.elim b b) u.weights))
