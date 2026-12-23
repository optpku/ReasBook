/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_27
import ReasLib.Analysis.Convex.Ellipsoid.Rounding

open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_29.lean
Definition 7.29 describes ellipsoidal roundings of convex centrally symmetric bodies
in ℝⁿ. The formal predicate applies to any set `C`. It requires a positive-definite
matrix `G` and a zero-centered `β`-rounding at `β = gamma * Real.sqrt (n : ℝ)`.
Thus the centered unit ellipsoid lies in `C`, and the centered ellipsoid of radius
`β` contains `C`. The rounding gives a `Fact` recording positivity and both inclusions.
-/
#check (@_root_.IsEllipsoidalRounding :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) → ℝ → Matrix (Fin n) (Fin n) ℝ → Prop)

#check (@_root_.IsEllipsoidalRounding.posDef :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ},
    IsEllipsoidalRounding C gamma G → G.PosDef)

#check (@_root_.IsEllipsoidalRounding.toIsBetaRounding :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ},
    IsEllipsoidalRounding C gamma G →
      IsBetaRounding C (gamma * Real.sqrt (n : ℝ)) G (0 : EuclideanSpace ℝ (Fin n)))

#check (@_root_.IsEllipsoidalRounding.unit_ellipsoid_subset :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ},
    IsEllipsoidalRounding C gamma G → W[1](G) ⊆ C)

#check (@_root_.IsEllipsoidalRounding.subset_outer_ellipsoid :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ},
    IsEllipsoidalRounding C gamma G → C ⊆ W[(gamma * Real.sqrt (n : ℝ))](G))

#check (@_root_.IsEllipsoidalRounding.toFact :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {G : Matrix (Fin n) (Fin n) ℝ},
    IsEllipsoidalRounding C gamma G →
      Fact (G.PosDef ∧ W[1](G) ⊆ C ∧ C ⊆ W[(gamma * Real.sqrt (n : ℝ))](G)))

/- An initial approximation uses a positive-definite matrix `G0` whose centered unit
ellipsoid lies in `C` and whose centered ellipsoid of some radius `R ≥ 1` contains `C`. -/
#check (@_root_.IsInitialApproximation :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ → Prop)

#check (@_root_.IsInitialApproximation.posDef :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ},
    IsInitialApproximation C G0 → G0.PosDef)

#check (@_root_.IsInitialApproximation.exists_betaRounding :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ},
    IsInitialApproximation C G0 →
      ∃ R : ℝ, 1 ≤ R ∧ IsBetaRounding C R G0 (0 : EuclideanSpace ℝ (Fin n)))

#check (@_root_.IsInitialApproximation.unit_ellipsoid_subset :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ},
    IsInitialApproximation C G0 → W[1](G0) ⊆ C)

#check (@_root_.IsInitialApproximation.exists_outer_radius :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {G0 : Matrix (Fin n) (Fin n) ℝ},
    IsInitialApproximation C G0 → ∃ R : ℝ, 1 ≤ R ∧ C ⊆ W[R](G0))
