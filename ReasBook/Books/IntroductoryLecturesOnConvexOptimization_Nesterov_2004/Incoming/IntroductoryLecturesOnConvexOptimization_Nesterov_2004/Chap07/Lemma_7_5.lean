/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_31
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_26
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_20
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_17
import ReasLib.Analysis.Convex.Ellipsoid.Rounding
import ReasLib.Analysis.Convex.Ellipsoid.RoundingDeterminant
import ReasLib.Analysis.Convex.OneSidedRounding

open scoped EllipsoidNotation PositiveDefMatrixNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_5.lean
Lemma 7.5 (1). At nonzero dual radius, the translated one-sided rounding ellipsoid lies in
the convex hull of the unit ellipsoid with shape `G.1` and the point `g`. The comparison is
between the shifted support and the maximum of the two supports of the hull.
-/
#check (_root_.oneSidedRoundingEllipsoid_subset_convexHullOfWeightedUnitBallAndPoint :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    {α : ℝ}
    (_ : ‖g‖[G,*] ≠ 0)
    (_ : α ∈ Set.Ico (0 : ℝ) 1),
    W[1](((((‖g‖[G,*] - 1) / (2 * ‖g‖[G,*])) * α) • g),
      (oneSidedRoundingUpdatedMatrix G g α)) ⊆
        convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))))

/- At zero dual radius the centered ellipsoid with shape `(1 - α) • G.1` lies in the same hull. -/
#check (_root_.centeredOneSidedRoundingEllipsoid_subset_hull_of_dualNorm_eq_zero :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    {α : ℝ}
    (_ : ‖g‖[G,*] = 0)
    (_ : α ∈ Set.Ico (0 : ℝ) 1),
    W[1]((0 : EuclideanSpace ℝ (Fin n)), ((1 - α) • G.1)) ⊆
      convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))))

/- Equation (7.u274) gives the multiplicative determinant ratio. -/
#check (_root_.oneSidedRoundingUpdatedMatrix_detRatio :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    {α : ℝ}
    (_ : ‖g‖[G,*] ≠ 0)
    (_ : α ∈ Set.Ico (0 : ℝ) 1),
    Matrix.det (oneSidedRoundingUpdatedMatrix G g α) / Matrix.det G.1 =
      (1 - α) ^ (n - 1) * (1 + α * ((‖g‖[G,*] - 1) / 2)) ^ (2 : ℕ))

/- The potential is the logarithm of the determinant ratio on the nonzero-radius branch. -/
#check (_root_.oneSidedRoundingPotential_eq_log_det_ratio :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    {α : ℝ}
    (_ : ‖g‖[G,*] ≠ 0)
    (_ : α ∈ Set.Ico (0 : ℝ) 1),
    oneSidedRoundingPotential G g α =
      Real.log (Matrix.det (oneSidedRoundingUpdatedMatrix G g α) / Matrix.det G.1))

/- For the maximizer clause the explicit step is feasible when `2 ≤ n ≤ r`. -/
#check (_root_.oneSidedRoundingAlphaStar_mem_Ico :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : 2 ≤ n)
    (_ : (n : ℝ) ≤ ‖g‖[G,*]),
    oneSidedRoundingAlphaStar G g ∈ Set.Ico (0 : ℝ) 1)

/- In dimension one the step is zero at radius one and one elsewhere. -/
#check (_root_.oneSidedRoundingAlphaStar_eq_if_dualRadius_eq_one_of_dim_one :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : n = 1),
    oneSidedRoundingAlphaStar G g = if ‖g‖[G,*] = 1 then 0 else 1)

/- Clause (2) gives maximality on `[0, 1)`. -/
#check (_root_.oneSidedRoundingPotential_isMaxOn_alphaStar :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : 2 ≤ n)
    (_ : (n : ℝ) ≤ ‖g‖[G,*]),
    IsMaxOn (oneSidedRoundingPotential G g) (Set.Ico (0 : ℝ) 1)
      (oneSidedRoundingAlphaStar G g))

/- Clause (3) evaluates the optimal potential as in equation (7.u275). -/
#check (_root_.oneSidedRoundingPotential_alphaStar_value :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : 2 ≤ n)
    (_ : (n : ℝ) ≤ ‖g‖[G,*]),
    oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) =
      2 * Real.log
          ((‖g‖[G,*] + 1) / ((n : ℝ) + 1)) +
        ((n : ℝ) - 1) *
          Real.log
            ((((n : ℝ) - 1) * (‖g‖[G,*] + 1)) /
              (((n : ℝ) + 1) * (‖g‖[G,*] - 1))))

/- Clause (4) bounds the potential using the logarithmic gap in the normalized excess. -/
#check (_root_.oneSidedRoundingPotential_alphaStar_lower_bound_log :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : 2 ≤ n)
    (_ : (n : ℝ) ≤ ‖g‖[G,*]),
    2 *
        (Real.log (1 + oneSidedRoundingSigma G g) -
          oneSidedRoundingSigma G g / (1 + oneSidedRoundingSigma G g)) ≤
      oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g))

/- Clause (5) gives a rational lower bound in the normalized excess. -/
#check (_root_.oneSidedRoundingPotential_alphaStar_lower_bound_rational :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n))
    (_ : 2 ≤ n)
    (_ : (n : ℝ) ≤ ‖g‖[G,*]),
    2 * (oneSidedRoundingSigma G g ^ (2 : ℕ)) /
        ((1 + oneSidedRoundingSigma G g) * (2 + oneSidedRoundingSigma G g)) ≤
      oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g))

/- The definitions of the potential, normalized excess and step use total real division. The
conditions on radius and dimension belong to the corresponding theorems. -/
#check (_root_.oneSidedRoundingPotential :
  ∀ {n : ℕ},
    {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)

#check (_root_.oneSidedRoundingPotential_def :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    oneSidedRoundingPotential G g α =
      2 * Real.log (1 + α * ((‖g‖[G,*] - 1) / 2)) +
        ((n : ℝ) - 1) * Real.log (1 - α))

#check (_root_.oneSidedRoundingSigma :
  ∀ {n : ℕ},
    {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.oneSidedRoundingSigma_def :
  ∀ {n : ℕ}
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    oneSidedRoundingSigma G g =
      (‖g‖[G,*] - (n : ℝ)) / ((n : ℝ) + 1))

#check (_root_.oneSidedRoundingAlphaStar :
  ∀ {n : ℕ},
    {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → EuclideanSpace ℝ (Fin n) → ℝ)
