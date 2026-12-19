/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_1
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_3

noncomputable section

namespace QuadraticProgram

-- Domain-style sampling in Chapter 9:
-- * core/canonical owner: `QuadraticProgram` from `Definition_9_1_extra_1`
-- * derived dual API: `DualVariable`, `SatisfiesDualStationarity`, `dualObjective`, and
--   `IsDualFeasible` from
--   `Theorem_9_2_1`
-- * bridge/view here: Exercise 9.3 identifies that explicit dual objective with the infimum of
--   the canonical quadratic-program Lagrangian from `Theorem_9_2_3`
--
-- Primitive data stay upstream in the chapter owner. This file contributes only the source-facing
-- bridge theorem.

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

open scoped QuadraticProgram

/-- Helper for Chapter09 Exercise 9.3: the canonical center
`WithLp.toLp 2 ((⅟ P.G).mulVec dual.y)` is sent back to `dual.y` by `P.G`. -/
lemma stationaryCenter_eq_mulVec_invOf
    (P : QuadraticProgram n me mi) [Invertible P.G] (dual : DualVariable P) :
    dual.y = P.G.mulVec (WithLp.toLp 2 ((⅟ P.G).mulVec dual.y)) := by
  -- Put the inverse-defined center into the owner-level `Point` normal form.
  symm
  simpa [Matrix.mulVec_mulVec] using
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec dual.y) (mul_invOf_self P.G)

/-- Helper for Chapter09 Exercise 9.3: for a stationary dual variable, the fixed-multiplier
Lagrangian differs from the explicit dual objective by the centered quadratic energy around any
compatible center `x0`. -/
lemma lagrangian_sub_dualObjective_eq_centeredEnergy_of_stationarity
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {dual : DualVariable P} (hstation : P.SatisfiesDualStationarity dual)
    {x0 : Point} (hy0 : dual.y = P.G.mulVec x0) (x : Point) :
    ℒ[P] x dual.multiplier - P.dualObjective hG dual =
      (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
  -- Local instance justification (matrix inverse): the explicit dual objective and the center
  -- identity both use `⅟ P.G`.
  letI : Invertible P.G := hG.isUnit.invertible
  have hyInv0 : (⅟ P.G).mulVec dual.y = x0 := by
    -- Rewrite the compatible center through the left-inverse identity once.
    rw [hy0]
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.mulVec x0) (invOf_mul_self P.G)
  have hGTranspose : P.G.transpose = P.G := by
    -- Positive-definite matrices are symmetric in the Chapter 9 owner.
    simpa [Matrix.IsSymm] using P.hG_symm
  have hcrossLeft : dotProduct x0 (P.G.mulVec x) = dotProduct dual.y x := by
    -- Move `P.G` across the pairing and then use `dual.y = P.G.mulVec x0`.
    calc
      dotProduct x0 (P.G.mulVec x) = dotProduct (P.G.transpose.mulVec x0) x := by
        exact QuadraticProgram.dotProduct_mulVec_eq_transpose_mulVec (A := P.G) x0 x
      _ = dotProduct (P.G.mulVec x0) x := by
        rw [hGTranspose]
      _ = dotProduct dual.y x := by
        rw [hy0]
  have hcrossRight : dotProduct x (P.G.mulVec x0) = dotProduct dual.y x := by
    -- The second mixed term is the same compatible pairing written from the other side.
    rw [hy0, dotProduct_comm]
  have hquad0 :
      dotProduct x0 (P.G.mulVec x0) =
        dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
    -- The quadratic value at the center is the inverse-energy of `dual.y`.
    calc
      dotProduct x0 (P.G.mulVec x0) = dotProduct (P.G.mulVec x0) x0 := by
        rw [dotProduct_comm]
      _ = dotProduct dual.y x0 := by
        rw [hy0]
      _ = dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
        rw [hyInv0]
  have henergy :
      (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) =
        (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) - dotProduct dual.y x +
          (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
    -- Expand the centered quadratic form and identify both mixed terms with the same
    -- `dual.y` pairing.
    change
      (1 / 2 : ℝ) * dotProduct (x.ofLp - x0.ofLp) (P.G.mulVec (x.ofLp - x0.ofLp)) =
        (1 / 2 : ℝ) * dotProduct x.ofLp (P.G.mulVec x.ofLp) -
          dotProduct dual.y.ofLp x.ofLp +
          (1 / 2 : ℝ) * dotProduct dual.y.ofLp ((⅟ P.G).mulVec dual.y.ofLp)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hcrossLeft, hcrossRight, hquad0]
    ring
  have hpair := P.stationarityPairing_eq hstation x
  -- Reduce the Lagrangian-dual gap to the stationarity pairing, then rewrite it as the
  -- centered quadratic energy.
  calc
    ℒ[P] x dual.multiplier - P.dualObjective hG dual =
        (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) - dotProduct dual.y x +
          (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
            rw [QuadraticProgram.dualObjective, QuadraticProgram.lagrangian_eq, P.objective_eq,
              dotProduct_sub, dotProduct_sub, dotProduct_comm P.beq dual.eqMultiplier,
              dotProduct_comm P.bineq dual.ineqMultiplier]
            linarith
    _ = (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
        rw [← henergy]

/-- Helper for Chapter09 Exercise 9.3: every stationary dual variable gives a global lower bound
for the fixed-multiplier Lagrangian. -/
lemma dualObjective_le_lagrangian_of_stationarity
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {dual : DualVariable P} (hstation : P.SatisfiesDualStationarity dual)
    {x0 : Point} (hy0 : dual.y = P.G.mulVec x0) (x : Point) :
    P.dualObjective hG dual ≤ ℒ[P] x dual.multiplier := by
  have hGap :=
    P.lagrangian_sub_dualObjective_eq_centeredEnergy_of_stationarity hG hstation hy0 x
  have hEnergyNonneg :
      0 ≤ (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
    -- Positive definiteness makes the centered quadratic energy nonnegative.
    have hCore :
        0 ≤ dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
      simpa using hG.posSemidef.dotProduct_mulVec_nonneg (x - x0)
    nlinarith
  -- The exact gap identity is now a nonnegative quantity.
  linarith

/-- Chapter09 Exercise 9.3: when `P.G` is positive definite, the explicit dual objective from
`(9.2.8)` equals the infimum over `x : ℝ^n` of the Chapter 9 quadratic-program Lagrangian with
the multiplier pair `(dual.eqMultiplier, dual.ineqMultiplier)` for every dual variable `dual`
satisfying the stationarity relation `(9.2.9)`. The inequality-multiplier nonnegativity from
`(9.2.10)` is irrelevant for this identity and is recovered later by passing to a dual-feasible
variable. This is the source bridge identifying the explicit dual objective formula with the
Lagrangian dual of `(9.1.1)`-`(9.1.3)`. -/
theorem dualObjective_eq_sInf_lagrangian_of_stationarity
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) (dual : DualVariable P)
    (hstationarity : P.SatisfiesDualStationarity dual) :
    P.dualObjective hG dual =
      sInf (Set.range fun x : Point ↦ ℒ[P] x (dual.eqMultiplier, dual.ineqMultiplier)) := by
  -- Local instance justification (matrix inverse): the canonical center is defined by `⅟ P.G`.
  letI : Invertible P.G := hG.isUnit.invertible
  let x0 : Point := WithLp.toLp 2 ((⅟ P.G).mulVec dual.y)
  have hy0 : dual.y = P.G.mulVec x0 := by
    -- Use the inverse-defined center as the unique stationary anchor for the Lagrangian bowl.
    simpa [x0] using P.stationaryCenter_eq_mulVec_invOf dual
  have hAnchor : P.dualObjective hG dual = ℒ[P] x0 dual.multiplier := by
    -- The compatible center identifies the explicit dual objective with one Lagrangian value.
    exact P.dualObjective_eq_lagrangian_of_y_eq_mulVec hG hstationarity hy0
  have hLower :
      ∀ x : Point, P.dualObjective hG dual ≤ ℒ[P] x dual.multiplier := by
    -- The fixed-multiplier Lagrangian is bounded below by the dual objective at every point.
    intro x
    exact P.dualObjective_le_lagrangian_of_stationarity hG hstationarity hy0 x
  have hBddBelow : BddBelow (Set.range fun x : Point ↦ ℒ[P] x dual.multiplier) := by
    -- Package the universal lower bound as the `BddBelow` witness needed by `csInf_le`.
    refine ⟨P.dualObjective hG dual, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hLower x
  -- The infimum is bounded below by the dual objective and attained at the canonical center.
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty (fun x : Point ↦ ℒ[P] x dual.multiplier)) ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact hLower x
  · calc
      sInf (Set.range fun x : Point ↦ ℒ[P] x dual.multiplier) ≤ ℒ[P] x0 dual.multiplier := by
        exact csInf_le hBddBelow ⟨x0, rfl⟩
      _ = P.dualObjective hG dual := by
        symm
        exact hAnchor

end QuadraticProgram
