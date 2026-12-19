/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

import ReasLib.Analysis.Order.BoxBisection
import ReasLib.MeasureTheory.Lebesgue.BoxBisection

open MeasureTheory

/- Proposition 3.43 lies in the chapter's midpoint-bisection box geometry domain.

Sampled owner-style declarations before refinement:
* mathlib `midpoint ℝ` and `pi_midpoint_apply`, the canonical affine midpoint owner for coordinate
  updates;
* mathlib `Real.volume_Icc_pi_toReal`, the owner formula for the volume of a coordinate box;
* project `FeasibilityResistingOracleState.currentLower` / `currentUpper` in `Algorithm_3_5`,
  whose recursive box transcript already uses the canonical midpoint owner.

Best owner abstraction:
* source-facing: midpoint bisection of one coordinate interval of a box and the resulting
  box-volume / side-length consequences;
* core/canonical: `midpoint ℝ` for the bisected endpoint and `Real.volume_Icc_pi_toReal` for box
  volume;
* bridge/view: the finite-block coverage predicate used only for the `n`-step consequence.

Primitive data:
* one box `Set.Icc a b`
* one chosen coordinate `i`
* one midpoint coordinate bisection step from `(a, b)` to `(a', b')`

Derived API:
* the exact side-length update at the bisected coordinate
* the resulting one-step volume-halving consequence
* the `n`-step side-length consequence under the block-coverage schedule hypothesis

This refinement keeps Proposition 3.43 source-facing, but removes the local arithmetic duplicate
of the midpoint construction and states the one-step volume theorem directly on the primitive
single-step box data instead of a packaged whole-sequence wrapper. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_43.lean
Proposition 3.43 (1) states that a midpoint coordinate bisection halves the volume of the box. -/
#check (_root_.IsMidpointCoordinateBisectionStep.volume_Icc_toReal_eq_half :
    ∀ {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (hbox : a ≤ b)
    (hstep : IsMidpointCoordinateBisectionStep a b a' b' i),
    (volume (Set.Icc a' b')).toReal = (1 / 2 : ℝ) * (volume (Set.Icc a b)).toReal)

/- Proposition 3.43 (2) states that a dimension-length block covering every coordinate
halves all endpoint differences. -/
#check (_root_.CoordinateBox.sideLengths_eq_half_after_bisection_block :
    ∀ {n : ℕ} (a b : ℕ → Fin n → ℝ) (bisectedCoordinate : ℕ → Fin n)
    (hstep : ∀ k,
      IsMidpointCoordinateBisectionStep
        (a k) (b k) (a (k + 1)) (b (k + 1)) (bisectedCoordinate k))
    (hcover : CoordinateBox.BisectionBlockCoversAllCoordinates n bisectedCoordinate)
    (k : ℕ),
    b (k + n) - a (k + n) = (1 / 2 : ℝ) • (b k - a k))

#check (_root_.IsMidpointCoordinateBisectionStep :
    {n : ℕ} → (a b a' b' : Fin n → ℝ) → (i : Fin n) → Prop)

#check (_root_.IsMidpointCoordinateBisectionStep.coordinateLength_eq_half :
    ∀ {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (h : IsMidpointCoordinateBisectionStep a b a' b' i),
    b' i - a' i = (b i - a i) / 2)

#check (_root_.midpointCoordinateBisectionStep_sideLengths_eq_update :
    ∀ {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (h : IsMidpointCoordinateBisectionStep a b a' b' i),
    b' - a' = Function.update (b - a) i ((b i - a i) / 2))

#check (_root_.CoordinateBox.BisectionBlockCoversAllCoordinates :
    (n : ℕ) → (bisectedCoordinate : ℕ → Fin n) → Prop)

#check (_root_.CoordinateBox.BisectionBlockCoversAllCoordinates.bijective :
    ∀ {n : ℕ} (bisectedCoordinate : ℕ → Fin n)
    (hcover : CoordinateBox.BisectionBlockCoversAllCoordinates n bisectedCoordinate)
    (k : ℕ),
    Function.Bijective (fun t : Fin n ↦ bisectedCoordinate (k + t)))
