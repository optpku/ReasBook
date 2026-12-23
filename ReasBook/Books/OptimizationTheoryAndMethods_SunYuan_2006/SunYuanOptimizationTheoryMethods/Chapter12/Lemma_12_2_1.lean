/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1.Linearization
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1.PenaltyPath
import SunYuanOptimizationTheoryMethods.Chapter14.OneSidedDirectionalDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

noncomputable section

open Filter
open scoped Topology

section

variable {n m : ℕ}

-- Domain sampling:
-- * primary domain: Wilson-Han-Powell SQP penalty analysis for a mixed equality/inequality
--   constrained problem on `ℝ^n`
-- * inspected owner abstractions in the project:
--   `StandardPenaltyProblem.constraintMap`, `StandardPenaltyProblem.constraintViolation`, and
--   `StandardPenaltyProblem.nonsmoothExactPenalty` in Chapter 10,
--   `WilsonHanPowellSubproblem` / `WilsonHanPowellSubproblem.SatisfiesKKT` in Chapter 12, and
--   the Chapter 1 `‖·‖₁` and `‖·‖∞` norm notation on finite coordinate spaces
-- * item-owned foundation modules reused here:
--   `linearizedConstraintValue` in `Lemma_12_2_1.Linearization` and
--   `StandardPenaltyProblem.l1ExactPenalty` / `sqpPenaltyPath` in
--   `Lemma_12_2_1.PenaltyPath`
-- * retained source-facing local layer here:
--   the mixed-constraint bridge to the canonical Wilson-Han-Powell KKT predicate on a combined
--   multiplier `λ`, together with the labeled derivative and descent statements

-- Semantic recall: `lineDeriv` / `HasLineDerivAt` is the canonical directional-derivative API,
-- and the repository owner `HasOneSidedDirectionalDerivAt` packages the right directional
-- derivative of the Chapter 12 penalty function along a search direction. The mixed-constraint
-- penalty object itself is already owned upstream by `StandardPenaltyProblem`, and the Chapter 12
-- SQP subproblem/KKT data are already owned by `WilsonHanPowellSubproblem`.

namespace StandardPenaltyProblem

private def eqConstraintIndex
    (problem : StandardPenaltyProblem n m) : Fin problem.eqCount → Fin m :=
  fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 problem.eqCount_le⟩

private def ineqConstraintIndex
    (problem : StandardPenaltyProblem n m) : Fin (m - problem.eqCount) → Fin m :=
  fun i ↦ ⟨problem.eqCount + i.1, by
    have hi := Nat.add_lt_add_left i.2 problem.eqCount
    simpa [Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using hi⟩

private def eqConstraintBlock
    (problem : StandardPenaltyProblem n m) (c : EuclideanSpace ℝ (Fin m)) :
    Fin problem.eqCount → ℝ :=
  fun i ↦ c (problem.eqConstraintIndex i)

private def ineqConstraintBlock
    (problem : StandardPenaltyProblem n m) (c : EuclideanSpace ℝ (Fin m)) :
    Fin (m - problem.eqCount) → ℝ :=
  fun i ↦ c (problem.ineqConstraintIndex i)

private def eqJacobianBlock
    (problem : StandardPenaltyProblem n m) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin problem.eqCount) (Fin n) ℝ :=
  fun i j ↦ A j (problem.eqConstraintIndex i)

private def ineqJacobianBlock
    (problem : StandardPenaltyProblem n m) (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (m - problem.eqCount)) (Fin n) ℝ :=
  fun i j ↦ A j (problem.ineqConstraintIndex i)

/-- The equality block of a source multiplier `λ`, indexed by the equality constraints of
`problem`. -/
def eqMultiplierBlock
    (problem : StandardPenaltyProblem n m) (lam : EuclideanSpace ℝ (Fin m)) :
    Fin problem.eqCount → ℝ :=
  fun i ↦ lam ⟨i.1, Nat.lt_of_lt_of_le i.2 problem.eqCount_le⟩

/-- The inequality block of a source multiplier `λ`, indexed by the inequality constraints of
`problem`. -/
def ineqMultiplierBlock
    (problem : StandardPenaltyProblem n m) (lam : EuclideanSpace ℝ (Fin m)) :
    Fin (m - problem.eqCount) → ℝ :=
  fun i ↦ lam ⟨problem.eqCount + i.1, by
    have hi := Nat.add_lt_add_left i.2 problem.eqCount
    simpa [Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using hi⟩

/-- The mixed equality/inequality SQP model at `(c, g, A, B)` viewed through the canonical
Chapter 12 owner `WilsonHanPowellSubproblem`. -/
def wilsonHanPowellSubproblem
    (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    WilsonHanPowellSubproblem n problem.eqCount (m - problem.eqCount) where
  B := B
  g := g.ofLp
  Aeq := problem.eqJacobianBlock A
  ceq := problem.eqConstraintBlock c
  Aineq := problem.ineqJacobianBlock A
  cineq := problem.ineqConstraintBlock c

/-- The source multiplier `lam` satisfies the canonical Chapter 12 KKT system for the mixed
SQP subproblem at `(c, g, A, B)` and Euclidean direction `d`, viewed through
`problem.wilsonHanPowellSubproblem c g A B`. This is a thin bridge to the owner
`WilsonHanPowellSubproblem.SatisfiesKKT`. -/
abbrev SatisfiesKKT
    (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  (problem.wilsonHanPowellSubproblem c g A B).SatisfiesKKT
    d.ofLp
    (-problem.eqMultiplierBlock lam)
    (-problem.ineqMultiplierBlock lam)

/-- Unfolding `problem.SatisfiesKKT c g A B d lam` gives the canonical Chapter 12 KKT predicate
on the transported direction and multiplier blocks. -/
theorem satisfiesKKT_iff
    (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    problem.SatisfiesKKT c g A B d lam ↔
      (problem.wilsonHanPowellSubproblem c g A B).SatisfiesKKT
        d.ofLp
        (-problem.eqMultiplierBlock lam)
        (-problem.ineqMultiplierBlock lam) :=
  Iff.rfl

/-- The linearized SQP constraint vector `c + Aᵀ d` is primal feasible exactly when it belongs
to `problem.feasibleConstraintSet`. -/
theorem mem_feasibleConstraintSet_iff_linearizedConstraintValue
    (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    linearizedConstraintValue c A d ∈ problem.feasibleConstraintSet ↔
      (∀ i : Fin m, i.1 < problem.eqCount → linearizedConstraintValue c A d i = 0) ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ linearizedConstraintValue c A d i :=
  problem.mem_feasibleConstraintSet_iff (linearizedConstraintValue c A d)

/-- A direction is feasible for `problem.wilsonHanPowellSubproblem c g A B` exactly when the
source linearized constraint vector `c + Aᵀ d` belongs to `problem.feasibleConstraintSet`. -/
theorem mem_wilsonHanPowellSubproblem_iff
    (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ∈ problem.wilsonHanPowellSubproblem c g A B ↔
      linearizedConstraintValue c A d ∈ problem.feasibleConstraintSet := by
  -- Route correction: normalize both feasibility predicates to the same coordinatewise
  -- equalities and inequalities for `c + Aᵀ d`.
  rw [WilsonHanPowellSubproblem.mem_iff, problem.mem_feasibleConstraintSet_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩
    constructor
    · intro i hi
      -- Read the equality block constraint at the corresponding source coordinate.
      let j : Fin problem.eqCount := ⟨i.1, hi⟩
      have hcoord := congrArg (fun y : Fin problem.eqCount → ℝ ↦ y j) hEq
      simpa [linearizedConstraintValue, StandardPenaltyProblem.wilsonHanPowellSubproblem,
        eqConstraintBlock, eqJacobianBlock, eqConstraintIndex, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply, j, add_comm]
        using hcoord
    · intro i hi
      -- Reindex the inequality block back to the source coordinate `i`.
      let j : Fin (m - problem.eqCount) := ⟨i.1 - problem.eqCount, by
        have hlt : i.1 < m := i.2
        omega⟩
      have hj : problem.ineqConstraintIndex j = i := by
        ext
        simp [ineqConstraintIndex, j, Nat.add_sub_of_le hi]
      have hcoord' :
          0 ≤ linearizedConstraintValue c A d (problem.ineqConstraintIndex j) := by
        have hcoord := hIneq j
        simpa [linearizedConstraintValue, StandardPenaltyProblem.wilsonHanPowellSubproblem,
          ineqConstraintBlock, ineqJacobianBlock, ineqConstraintIndex, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply, j, add_comm]
          using hcoord
      simpa [hj] using hcoord'
  · rintro ⟨hEq, hIneq⟩
    constructor
    · ext j
      -- The source equality coordinates give the equality block of the subproblem.
      have hcoord := hEq (problem.eqConstraintIndex j) j.2
      simpa [linearizedConstraintValue, StandardPenaltyProblem.wilsonHanPowellSubproblem,
        eqConstraintBlock, eqJacobianBlock, eqConstraintIndex, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply, add_comm]
        using hcoord
    · intro j
      -- The source inequality coordinates give the inequality block of the subproblem.
      have hi : problem.eqCount ≤ (problem.ineqConstraintIndex j).1 := by
        exact Nat.le.intro rfl
      have hcoord := hIneq (problem.ineqConstraintIndex j) hi
      simpa [linearizedConstraintValue, StandardPenaltyProblem.wilsonHanPowellSubproblem,
        ineqConstraintBlock, ineqJacobianBlock, ineqConstraintIndex, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.toLp_apply, add_comm]
        using hcoord

/-- If `lam` satisfies the canonical Chapter 12 KKT conditions for the mixed SQP subproblem,
then the source linearized constraint vector `c + Aᵀ d` is primal feasible. -/
theorem linearizedConstraintValue_mem_feasibleConstraintSet_of_satisfiesKKT
    {problem : StandardPenaltyProblem n m}
    {c : EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (h : problem.SatisfiesKKT c g A B d lam) :
    linearizedConstraintValue c A d ∈ problem.feasibleConstraintSet := by
  exact
    (mem_wilsonHanPowellSubproblem_iff
      problem c g A B d).1 h.feasible

end StandardPenaltyProblem

/-- `IsOneSidedDescentDirection φ x d` means that moving from `x` along `d` with all
sufficiently small positive step sizes strictly decreases `φ`. -/
def IsOneSidedDescentDirection
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ δ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) δ, φ (x + α • d) < φ x

/-- Unfolding `IsOneSidedDescentDirection φ x d` gives the small-positive-step decrease
condition. -/
theorem isOneSidedDescentDirection_iff
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    IsOneSidedDescentDirection φ x d ↔
      ∃ δ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) δ, φ (x + α • d) < φ x :=
  Iff.rfl

/-- Helper for Chapter12 Lemma 12.2.1: after transporting the source multiplier through the
sign-correct KKT bridge, every inequality coordinate of the source multiplier is nonpositive. -/
lemma sourceIneqMultiplier_nonpos_of_satisfiesKKT
    {problem : StandardPenaltyProblem n m}
    {c : EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    {d : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)}
    (h_kkt : problem.SatisfiesKKT c g A B d lam) :
    ∀ i : Fin m, problem.eqCount ≤ i.1 → lam i ≤ 0 := by
  intro i hi
  -- Reindex the source inequality coordinate into the imported inequality multiplier block.
  let j : Fin (m - problem.eqCount) := ⟨i.1 - problem.eqCount, by
    have hlt : i.1 < m := i.2
    omega⟩
  have hdual : 0 ≤ (-problem.ineqMultiplierBlock lam) j := h_kkt.dual_nonneg j
  have hneg : 0 ≤ -lam i := by
    -- Reading the transported inequality multiplier at `j` recovers `-lam i`.
    simpa [StandardPenaltyProblem.ineqMultiplierBlock, j, Nat.add_sub_of_le hi] using hdual
  linarith

/-- Helper for Chapter12 Lemma 12.2.1: if the source inequality multipliers are nonpositive,
then the multiplier term is bounded above by the `ℓ^∞-ℓ₁` norm product from the source proof. -/
lemma multiplierDotConstraint_le_mul_constraintViolationL1
    (problem : StandardPenaltyProblem n m)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (hineq : ∀ i : Fin m, problem.eqCount ≤ i.1 → lam i ≤ 0) :
    dotProduct lam (problem.constraintMap x) ≤ ‖lam‖∞ * (c⁽-⁾[problem] x).l1Norm := by
  -- Bound each multiplier coordinate by the transported `ℓ^∞` norm once and reuse it.
  have hcoord_bound :
      ∀ i : Fin m, |lam i| ≤ ‖lam‖∞ := by
    intro i
    simpa [EuclideanSpace.linftyNorm_eq, linftyNorm, lpNorm] using
      (PiLp.norm_apply_le (x := WithLp.toLp (⊤ : ENNReal) lam.ofLp) i)
  have hcoord :
      ∀ i : Fin m,
        lam i * problem.constraint i x ≤ ‖lam‖∞ * |(c⁽-⁾[problem] x) i| := by
    intro i
    by_cases hi : i.1 < problem.eqCount
    · have hlam_left : -‖lam‖∞ ≤ lam i := (abs_le.mp (hcoord_bound i)).1
      have hlam_right : lam i ≤ ‖lam‖∞ := (abs_le.mp (hcoord_bound i)).2
      have hviolation :
          (c⁽-⁾[problem] x) i = problem.constraint i x := by
        simp [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi]
      by_cases hci : 0 ≤ problem.constraint i x
      · rw [hviolation, abs_of_nonneg hci]
        nlinarith
      · have hci' : problem.constraint i x ≤ 0 := le_of_not_ge hci
        rw [hviolation, abs_of_nonpos hci']
        nlinarith
    · have hi_ineq : problem.eqCount ≤ i.1 := Nat.le_of_not_lt hi
      have hlam_nonpos : lam i ≤ 0 := hineq i hi_ineq
      have hlam_abs : -lam i ≤ ‖lam‖∞ := by
        have hleft : -‖lam‖∞ ≤ lam i := (abs_le.mp (hcoord_bound i)).1
        linarith
      have hviolation :
          (c⁽-⁾[problem] x) i = min (problem.constraint i x) 0 := by
        simp [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi]
      by_cases hci : problem.constraint i x ≤ 0
      · rw [hviolation, min_eq_left hci, abs_of_nonpos hci]
        nlinarith
      · have hci_nonneg : 0 ≤ problem.constraint i x := le_of_not_ge hci
        rw [hviolation, min_eq_right hci_nonneg, abs_zero]
        nlinarith
  -- Sum the coordinatewise inequalities and rewrite the `ℓ₁` norm as the sum of absolute values.
  calc
    dotProduct lam (problem.constraintMap x)
        = ∑ i : Fin m, lam i * problem.constraint i x := by
            simp [StandardPenaltyProblem.constraintMap, dotProduct, PiLp.toLp_apply]
    _ ≤ ∑ i : Fin m, ‖lam‖∞ * |(c⁽-⁾[problem] x) i| := by
          exact Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ‖lam‖∞ * (c⁽-⁾[problem] x).l1Norm := by
          rw [EuclideanSpace.l1Norm_eq_sum_abs, Finset.mul_sum]

/-- Helper for Chapter12 Lemma 12.2.1: a strictly negative right directional derivative forces
strict decrease of the scalar path for all sufficiently small positive step sizes. -/
lemma isOneSidedDescentDirection_of_hasOneSidedDirectionalDerivAt_neg
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)}
    (h_dir : HasOneSidedDirectionalDerivAt φ (oneSidedDirectionalDeriv φ x d) x d)
    (hneg : oneSidedDirectionalDeriv φ x d < 0) :
    IsOneSidedDescentDirection φ x d := by
  -- Move the derivative witness from the closed ray `Ici 0` to the open ray `Ioi 0`.
  rw [HasOneSidedDirectionalDerivAt] at h_dir
  have hderivIoi :
      HasDerivWithinAt (fun t : ℝ ↦ φ (x + t • d))
        (oneSidedDirectionalDeriv φ x d) (Set.Ioi 0) 0 := by
    simpa using h_dir.Ioi_of_Ici
  have hslope :
      Filter.Tendsto (slope (fun t : ℝ ↦ φ (x + t • d)) 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (oneSidedDirectionalDeriv φ x d)) := by
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hderivIoi
  have hlt :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (φ (x + t • d) - φ x) / t < 0 := by
    -- A negative derivative keeps nearby positive secant quotients negative.
    have hlt' :
        ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          slope (fun t : ℝ ↦ φ (x + t • d)) 0 t < 0 :=
      hslope.eventually (Iio_mem_nhds hneg)
    simpa [slope_def_field] using hlt'
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hlt with ⟨u, hu, hu_sub⟩
  rcases Metric.mem_nhds_iff.mp hu with ⟨δ, hδ_pos, hδ_sub⟩
  refine ⟨δ / 2, by linarith, ?_⟩
  intro α hα
  have hα_ltδ : α < δ := by
    linarith [hα.2, hδ_pos]
  have hα_mem_ball : α ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hα.1.le] using hα_ltδ
  have hα_mem_u : α ∈ u := hδ_sub hα_mem_ball
  have hquot : (φ (x + α • d) - φ x) / α < 0 := hu_sub ⟨hα_mem_u, hα.1⟩
  have hsub : φ (x + α • d) - φ x < 0 := by
    have hmul := (div_lt_iff₀ hα.1).mp hquot
    simpa using hmul
  linarith

/-- Helper for Chapter12 Lemma 12.2.1: if `u(0) = 0` and `u` has a right derivative `v`, then
`t ↦ |u t|` has right derivative `|v|`. -/
lemma hasDerivWithinAt_abs_of_zero
    {u : ℝ → ℝ} {v : ℝ}
    (hu : HasDerivWithinAt u v (Set.Ici 0) 0)
    (h0 : u 0 = 0) :
    HasDerivWithinAt (fun t : ℝ ↦ |u t|) |v| (Set.Ici 0) 0 := by
  -- Move to the open positive ray so the slope formulas no longer carry a puncture.
  have huIoi : HasDerivWithinAt u v (Set.Ioi 0) 0 := hu.Ioi_of_Ici
  have hslope :
      Tendsto (slope (fun t : ℝ ↦ |u t|) 0) (𝓝[Set.Ioi 0] 0) (𝓝 |v|) := by
    have huSlope :
        Tendsto (slope u 0) (𝓝[Set.Ioi 0] 0) (𝓝 v) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp huIoi
    have habsSlope :
        (fun t : ℝ ↦ slope (fun t : ℝ ↦ |u t|) 0 t) =ᶠ[𝓝[Set.Ioi 0] 0]
          fun t : ℝ ↦ |slope u 0 t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      simp [slope_def_field, h0, abs_div, abs_of_pos ht_pos]
    exact Filter.Tendsto.congr' habsSlope.symm <| continuous_abs.continuousAt.tendsto.comp huSlope
  exact
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).2 hslope).Ici_of_Ioi

/-- Helper for Chapter12 Lemma 12.2.1: the clipped scalar violation `|min a 0|` is the
negative-part expression `(|a| - a) / 2`. -/
lemma abs_min_zero_eq_half_abs_sub (a : ℝ) :
    |min a 0| = (|a| - a) / 2 := by
  -- Split by the sign of `a`, so both the minimum and the absolute value simplify directly.
  by_cases ha : a ≤ 0
  · have hrhs : (|a| - a) / 2 = -a := by
      rw [abs_of_nonpos ha]
      nlinarith
    simpa [min_eq_left ha, abs_of_nonpos ha] using hrhs.symm
  · have ha' : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
    simp [min_eq_right ha', abs_of_nonneg ha']

/-- Helper for Chapter12 Lemma 12.2.1: when the equality-coordinate linearization satisfies
`u 0 + v = 0`, the right derivative of `t ↦ |u t|` is `- |u 0|`. -/
lemma eqViolationCoordinate_hasDerivWithinAt_of_linearizedEqZero
    {u : ℝ → ℝ} {v : ℝ}
    (hu : HasDerivWithinAt u v (Set.Ici 0) 0)
    (hlin : u 0 + v = 0) :
    HasDerivWithinAt (fun t ↦ |u t|) (-|u 0|) (Set.Ici 0) 0 := by
  -- Split on the base value of `u` so the absolute-value derivative becomes a standard branch.
  by_cases h0 : u 0 = 0
  · have hv : v = 0 := by linarith
    simpa [h0, hv] using hasDerivWithinAt_abs_of_zero hu h0
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have habs :
        HasDerivWithinAt (fun t ↦ |u t|) (-v) (Set.Ici 0) 0 := by
          simpa using (hu.hasFDerivWithinAt.abs_of_neg hneg).hasDerivWithinAt
      have hv : v = -u 0 := by linarith
      simpa [hv, abs_of_nonpos hneg.le] using habs
    · have habs :
        HasDerivWithinAt (fun t ↦ |u t|) v (Set.Ici 0) 0 := by
          simpa using (hu.hasFDerivWithinAt.abs_of_pos hpos).hasDerivWithinAt
      have hv : v = -u 0 := by linarith
      simpa [hv, abs_of_nonneg hpos.le] using habs

/-- Helper for Chapter12 Lemma 12.2.1: if the inequality-coordinate linearization satisfies
`0 ≤ u 0 + v`, then the clipped term `t ↦ |min (u t) 0|` has a right derivative bounded above by
`- |min (u 0) 0|`. -/
lemma ineqViolationCoordinate_hasDerivWithinAt_and_le_of_linearizedNonneg
    {u : ℝ → ℝ} {v : ℝ}
    (hu : HasDerivWithinAt u v (Set.Ici 0) 0)
    (hlin : 0 ≤ u 0 + v) :
    ∃ w, HasDerivWithinAt (fun t ↦ |min (u t) 0|) w (Set.Ici 0) 0 ∧
      w ≤ -|min (u 0) 0| := by
  -- Rewrite the clipped term as `( |u| - u ) / 2`, then use the appropriate absolute-value
  -- branch at the base point.
  by_cases h0 : u 0 = 0
  · have hv_nonneg : 0 ≤ v := by linarith
    have habs :
        HasDerivWithinAt (fun t ↦ |u t|) |v| (Set.Ici 0) 0 :=
      hasDerivWithinAt_abs_of_zero hu h0
    have hsub :
        HasDerivWithinAt (fun t ↦ |u t| - u t) (|v| - v) (Set.Ici 0) 0 :=
      habs.sub hu
    have hfun :
        (fun t : ℝ ↦ |min (u t) 0|) = fun t ↦ (|u t| - u t) / 2 := by
      funext t
      exact abs_min_zero_eq_half_abs_sub (u t)
    have hclip :
        HasDerivWithinAt (fun t ↦ |min (u t) 0|) ((|v| - v) / 2) (Set.Ici 0) 0 := by
      rw [hfun]
      simpa [div_eq_mul_inv, mul_comm] using hsub.const_mul ((2 : ℝ)⁻¹)
    refine ⟨0, ?_, ?_⟩
    · have hv_abs : |v| = v := abs_of_nonneg hv_nonneg
      simpa [hv_abs] using hclip
    · simp [h0]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have habs :
        HasDerivWithinAt (fun t ↦ |u t|) (-v) (Set.Ici 0) 0 := by
          simpa using (hu.hasFDerivWithinAt.abs_of_neg hneg).hasDerivWithinAt
      have hsub :
          HasDerivWithinAt (fun t ↦ |u t| - u t) (-v - v) (Set.Ici 0) 0 :=
        habs.sub hu
      have hfun :
          (fun t : ℝ ↦ |min (u t) 0|) = fun t ↦ (|u t| - u t) / 2 := by
        funext t
        exact abs_min_zero_eq_half_abs_sub (u t)
      have hclip :
          HasDerivWithinAt (fun t ↦ |min (u t) 0|) ((-v - v) / 2) (Set.Ici 0) 0 := by
        rw [hfun]
        simpa [div_eq_mul_inv, mul_comm] using hsub.const_mul ((2 : ℝ)⁻¹)
      refine ⟨-v, ?_, ?_⟩
      · have hw : ((-v - v) / 2 : ℝ) = -v := by
          nlinarith
        simpa [hw] using hclip
      · have hbound : -v ≤ u 0 := by
          linarith
        simpa [min_eq_left hneg.le, abs_of_nonpos hneg.le] using hbound
    · have habs :
        HasDerivWithinAt (fun t ↦ |u t|) v (Set.Ici 0) 0 := by
          simpa using (hu.hasFDerivWithinAt.abs_of_pos hpos).hasDerivWithinAt
      have hsub :
          HasDerivWithinAt (fun t ↦ |u t| - u t) (v - v) (Set.Ici 0) 0 :=
        habs.sub hu
      have hfun :
          (fun t : ℝ ↦ |min (u t) 0|) = fun t ↦ (|u t| - u t) / 2 := by
        funext t
        exact abs_min_zero_eq_half_abs_sub (u t)
      have hclip :
          HasDerivWithinAt (fun t ↦ |min (u t) 0|) ((v - v) / 2) (Set.Ici 0) 0 := by
        rw [hfun]
        simpa [div_eq_mul_inv, mul_comm] using hsub.const_mul ((2 : ℝ)⁻¹)
      refine ⟨0, ?_, ?_⟩
      · simpa using hclip
      · simp [min_eq_right hpos.le]

/-- Helper for Chapter12 Lemma 12.2.1: if the unit linearization `c(xk) + A_kᵀ d_k` is feasible,
then the one-sided directional derivative of `x ↦ ‖c⁽-⁾[problem] x‖₁` exists and is bounded by
`-‖c⁽-⁾[problem] xk‖₁`. -/
lemma constraintViolationL1_hasOneSidedDerivAt_and_le_of_linearizedFeasible
    (problem : StandardPenaltyProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n))
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_feas : linearizedConstraintValue (problem.constraintMap xk) Ak dk ∈ problem.feasibleConstraintSet) :
    HasOneSidedDirectionalDerivAt
        (fun x ↦ ‖c⁽-⁾[problem] x‖₁)
        (oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk)
        xk
        dk ∧
      oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk ≤
        -(c⁽-⁾[problem] xk).l1Norm := by
  classical
  have h_feas' :=
    (StandardPenaltyProblem.mem_feasibleConstraintSet_iff_linearizedConstraintValue
      problem (problem.constraintMap xk) Ak dk).1 h_feas
  rcases h_feas' with ⟨h_eq_feas, h_ineq_feas⟩
  let coordPath : Fin m → ℝ → ℝ :=
    fun i t ↦ |(c⁽-⁾[problem] (xk + t • dk)) i|
  have h_constraint_path :
      ∀ i : Fin m,
        HasDerivWithinAt
          (fun t : ℝ ↦ problem.constraint i (xk + t • dk))
          ((Matrix.toEuclideanLin Ak.transpose dk) i)
          (Set.Ici 0)
          0 := by
    intro i
    -- Reinterpret each directional derivative as the right derivative of the scalar path.
    simpa [HasLineDerivAt] using
      (show HasDerivWithinAt
          (fun t : ℝ ↦ problem.constraint i (xk + t • dk))
          ((Matrix.toEuclideanLin Ak.transpose dk) i)
          (Set.Ici 0)
          0 from
        (h_constraint i).hasDerivWithinAt)
  have h_eq_linearized :
      ∀ i : Fin m, i.1 < problem.eqCount →
        problem.constraint i xk + (Matrix.toEuclideanLin Ak.transpose dk) i = 0 := by
    intro i hi
    simpa [linearizedConstraintValue, StandardPenaltyProblem.constraintMap, PiLp.toLp_apply]
      using h_eq_feas i hi
  have h_ineq_linearized :
      ∀ i : Fin m, problem.eqCount ≤ i.1 →
        0 ≤ problem.constraint i xk + (Matrix.toEuclideanLin Ak.transpose dk) i := by
    intro i hi
    simpa [linearizedConstraintValue, StandardPenaltyProblem.constraintMap, PiLp.toLp_apply]
      using h_ineq_feas i hi
  have h_eq_coord :
      ∀ i : Fin m, i.1 < problem.eqCount →
        HasDerivWithinAt
          (coordPath i)
          (-|(c⁽-⁾[problem] xk) i|)
          (Set.Ici 0)
          0 := by
    intro i hi
    -- Equality coordinates reduce to the absolute value of the raw constraint path.
    simpa [coordPath, StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi] using
      eqViolationCoordinate_hasDerivWithinAt_of_linearizedEqZero
        (h_constraint_path i)
        (by simpa using h_eq_linearized i hi)
  have h_ineq_coord :
      ∀ i : Fin m, ¬ i.1 < problem.eqCount →
        ∃ w,
          HasDerivWithinAt (coordPath i) w (Set.Ici 0) 0 ∧
            w ≤ -|(c⁽-⁾[problem] xk) i| := by
    intro i hi
    have hcoord :=
      ineqViolationCoordinate_hasDerivWithinAt_and_le_of_linearizedNonneg
        (h_constraint_path i)
        (by simpa using h_ineq_linearized i (Nat.le_of_not_lt hi))
    rcases hcoord with ⟨w, hw, hw_le⟩
    refine ⟨w, ?_, ?_⟩
    · -- Inequality coordinates reduce to the clipped negative part of the raw constraint path.
      simpa [coordPath, StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi] using hw
    · simpa [StandardPenaltyProblem.constraintViolation, PiLp.toLp_apply, hi] using hw_le
  let coordSlope : Fin m → ℝ := fun i ↦
    if hi : i.1 < problem.eqCount then
      -|(c⁽-⁾[problem] xk) i|
    else
      Classical.choose (h_ineq_coord i hi)
  have h_coord_deriv :
      ∀ i : Fin m,
        HasDerivWithinAt (coordPath i) (coordSlope i) (Set.Ici 0) 0 := by
    intro i
    by_cases hi : i.1 < problem.eqCount
    · simpa [coordSlope, hi] using h_eq_coord i hi
    · simpa [coordSlope, hi] using (Classical.choose_spec (h_ineq_coord i hi)).1
  have h_coord_bound :
      ∀ i : Fin m, coordSlope i ≤ -|(c⁽-⁾[problem] xk) i| := by
    intro i
    by_cases hi : i.1 < problem.eqCount
    · simp [coordSlope, hi]
    · simpa [coordSlope, hi] using (Classical.choose_spec (h_ineq_coord i hi)).2
  have hsum :
      HasDerivWithinAt
        (fun t : ℝ ↦ ∑ i : Fin m, coordPath i t)
        (∑ i : Fin m, coordSlope i)
        (Set.Ici 0)
        0 :=
    HasDerivWithinAt.fun_sum fun i _ ↦ h_coord_deriv i
  have h_path :
      HasDerivWithinAt
        (fun t : ℝ ↦ ‖c⁽-⁾[problem] (xk + t • dk)‖₁)
        (∑ i : Fin m, coordSlope i)
        (Set.Ici 0)
        0 := by
    -- Rewrite the `ℓ₁` norm as the sum of coordinate absolute values before applying `hsum`.
    convert hsum using 1
    funext t
    rw [← EuclideanSpace.l1Norm_eq, EuclideanSpace.l1Norm_eq_sum_abs]
  have h_dir :
      HasOneSidedDirectionalDerivAt
        (fun x ↦ ‖c⁽-⁾[problem] x‖₁)
        (∑ i : Fin m, coordSlope i)
        xk
        dk := by
    simpa [HasOneSidedDirectionalDerivAt] using h_path
  have h_value :
      oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk =
        ∑ i : Fin m, coordSlope i :=
    h_dir.oneSidedDirectionalDeriv_eq
  have h_sum_bound :
      (∑ i : Fin m, coordSlope i) ≤ -(c⁽-⁾[problem] xk).l1Norm := by
    calc
      (∑ i : Fin m, coordSlope i)
          ≤ ∑ i : Fin m, -|(c⁽-⁾[problem] xk) i| := by
            exact Finset.sum_le_sum fun i _ ↦ h_coord_bound i
      _ = -(c⁽-⁾[problem] xk).l1Norm := by
            rw [EuclideanSpace.l1Norm_eq_sum_abs,
              ← Finset.sum_neg_distrib]
  refine ⟨?_, ?_⟩
  · simpa [h_value] using h_dir
  · calc
      oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk
          = ∑ i : Fin m, coordSlope i := h_value
      _ ≤ -(c⁽-⁾[problem] xk).l1Norm := h_sum_bound

/- Chapter12 Lemma 12.2.1 (1): let `dk` and `lamk` satisfy the source mixed-block
Wilson-Han-Powell KKT conditions for the linearized SQP model at `xk`, viewed through the
canonical owner `problem.wilsonHanPowellSubproblem (problem.constraintMap xk) gk Ak Bk`. If `gk`
and `Ak` are the directional first-order data of the objective and constraints at `xk` along
`dk`, and if the penalty parameter satisfies `0 ≤ σ`, then the one-sided directional derivative
of the exact-penalty owner `problem.l1ExactPenalty σ` at `xk` along `dk` is bounded above by
`- dkᵀ Bk dk - σ * ‖c⁽-⁾(xk)‖₁ + lamkᵀ c(xk)`. -/
/-- Under the KKT and directional-derivative hypotheses of Chapter 12 Lemma 12.2.1, the
canonical one-sided directional derivative of `problem.l1ExactPenalty σ` at `xk` along `dk`
exists. -/
theorem sqpPenalty_hasOneSidedDirectionalDerivAt_of_satisfiesKKT
    (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    HasOneSidedDirectionalDerivAt
      (problem.l1ExactPenalty σ)
      (oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk)
      xk
      dk := by
  -- Combine the smooth objective derivative with the one-sided derivative of the violation norm.
  have h_violation :=
    constraintViolationL1_hasOneSidedDerivAt_and_le_of_linearizedFeasible
      problem xk dk Ak h_constraint
      (StandardPenaltyProblem.linearizedConstraintValue_mem_feasibleConstraintSet_of_satisfiesKKT
        h_kkt)
  rcases h_violation with ⟨h_violation_dir, _⟩
  have h_objective_dir :
      HasOneSidedDirectionalDerivAt problem.objective (dotProduct gk dk) xk dk := by
    simpa [HasOneSidedDirectionalDerivAt, HasLineDerivAt] using
      (show HasDerivWithinAt (fun t : ℝ ↦ problem.objective (xk + t • dk))
          (dotProduct gk dk) (Set.Ici 0) 0 from
        h_objective.hasDerivWithinAt)
  have h_penalty_explicit :
      HasOneSidedDirectionalDerivAt
        (problem.l1ExactPenalty σ)
        (dotProduct gk dk + σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk)
        xk
        dk := by
    -- Route correction: assemble the penalty derivative from the objective term and the
    -- isolated `‖c⁽-⁾(x)‖₁` one-sided derivative instead of unfolding the penalty owner in place.
    rw [HasOneSidedDirectionalDerivAt] at h_objective_dir h_violation_dir ⊢
    convert h_objective_dir.add (h_violation_dir.const_mul σ) using 1
    · funext t
      simp [StandardPenaltyProblem.l1ExactPenalty_apply]
  have h_penalty_value :
      oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk =
        dotProduct gk dk + σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk :=
    h_penalty_explicit.oneSidedDirectionalDeriv_eq
  simpa [h_penalty_value] using h_penalty_explicit

/-- Helper for Chapter12 Lemma 12.2.1: the source multiplier pairing splits into the equality and
inequality blocks used by `problem.wilsonHanPowellSubproblem`. -/
lemma multiplierDotConstraint_eq_blockDotProducts
    (problem : StandardPenaltyProblem n m)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    dotProduct lam (problem.constraintMap x) =
      dotProduct (problem.eqMultiplierBlock lam)
          (problem.eqConstraintBlock (problem.constraintMap x)) +
        dotProduct (problem.ineqMultiplierBlock lam)
          (problem.ineqConstraintBlock (problem.constraintMap x)) := by
  let f : ℕ → ℝ := fun k ↦
    if hk : k < m then
      lam ⟨k, hk⟩ * problem.constraint ⟨k, hk⟩ x
    else
      0
  let fEq : ℕ → ℝ := fun k ↦
    if hk : k < problem.eqCount then
      lam ⟨k, Nat.lt_of_lt_of_le hk problem.eqCount_le⟩ *
        problem.constraint ⟨k, Nat.lt_of_lt_of_le hk problem.eqCount_le⟩ x
    else
      0
  let fIneq : ℕ → ℝ := fun k ↦
    if hk : k < m - problem.eqCount then
      lam ⟨problem.eqCount + k, by
        have hk' := Nat.add_lt_add_left hk problem.eqCount
        simpa [Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using hk'⟩ *
        problem.constraint ⟨problem.eqCount + k, by
          have hk' := Nat.add_lt_add_left hk problem.eqCount
          simpa [Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using hk'⟩ x
    else
      0
  have hfull :
      dotProduct lam (problem.constraintMap x) = Finset.sum (Finset.range m) f := by
    -- Rewrite the full source pairing as a range sum over `0, ..., m - 1`.
    simpa [f, StandardPenaltyProblem.constraintMap, dotProduct, PiLp.toLp_apply] using
      (Fin.sum_univ_eq_sum_range f m)
  have hm : problem.eqCount + (m - problem.eqCount) = m :=
    Nat.add_sub_of_le problem.eqCount_le
  have hsplit :
      Finset.sum (Finset.range m) f =
        Finset.sum (Finset.range problem.eqCount) f +
          Finset.sum (Finset.range (m - problem.eqCount)) (fun k ↦ f (problem.eqCount + k)) := by
    -- Split the source sum into the contiguous equality and inequality coordinate ranges.
    simpa [hm] using (Finset.sum_range_add f problem.eqCount (m - problem.eqCount))
  have hEqRange :
      Finset.sum (Finset.range problem.eqCount) f =
        Finset.sum (Finset.range problem.eqCount) fEq := by
    -- On the equality range, `f` and the explicit equality-block summand agree coordinatewise.
    refine Finset.sum_congr rfl ?_
    intro k hk_mem
    have hk : k < problem.eqCount := Finset.mem_range.mp hk_mem
    have hkm : k < m := Nat.lt_of_lt_of_le hk problem.eqCount_le
    simp [f, fEq, hk, hkm]
  have hEqDot :
      dotProduct (problem.eqMultiplierBlock lam)
          (problem.eqConstraintBlock (problem.constraintMap x)) =
        Finset.sum (Finset.range problem.eqCount) fEq := by
    -- The equality-block pairing is exactly the equality range sum.
    simpa [fEq, StandardPenaltyProblem.eqMultiplierBlock, StandardPenaltyProblem.eqConstraintBlock,
      StandardPenaltyProblem.eqConstraintIndex, StandardPenaltyProblem.constraintMap, dotProduct,
      PiLp.toLp_apply] using (Fin.sum_univ_eq_sum_range fEq problem.eqCount)
  have hIneqRange :
      Finset.sum (Finset.range (m - problem.eqCount)) (fun k ↦ f (problem.eqCount + k)) =
        Finset.sum (Finset.range (m - problem.eqCount)) fIneq := by
    -- On the shifted inequality range, `f` agrees with the explicit inequality-block summand.
    refine Finset.sum_congr rfl ?_
    intro k hk_mem
    have hk : k < m - problem.eqCount := Finset.mem_range.mp hk_mem
    have hk' := Nat.add_lt_add_left hk problem.eqCount
    have hkm : problem.eqCount + k < m := by
      simpa [Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using hk'
    simp [f, fIneq, hk, hkm]
  have hIneqDot :
      dotProduct (problem.ineqMultiplierBlock lam)
          (problem.ineqConstraintBlock (problem.constraintMap x)) =
        Finset.sum (Finset.range (m - problem.eqCount)) fIneq := by
    -- The inequality-block pairing is exactly the shifted inequality range sum.
    simpa [fIneq, StandardPenaltyProblem.ineqMultiplierBlock,
      StandardPenaltyProblem.ineqConstraintBlock, StandardPenaltyProblem.ineqConstraintIndex,
      StandardPenaltyProblem.constraintMap, dotProduct, PiLp.toLp_apply,
      Nat.add_sub_of_le problem.eqCount_le, Nat.add_assoc, Nat.add_left_comm] using
      (Fin.sum_univ_eq_sum_range fIneq (m - problem.eqCount))
  -- Reassemble the two block sums into the source full pairing.
  calc
    dotProduct lam (problem.constraintMap x) = Finset.sum (Finset.range m) f := hfull
    _ =
        Finset.sum (Finset.range problem.eqCount) f +
          Finset.sum (Finset.range (m - problem.eqCount)) (fun k ↦ f (problem.eqCount + k)) := hsplit
    _ =
        Finset.sum (Finset.range problem.eqCount) fEq +
          Finset.sum (Finset.range (m - problem.eqCount)) fIneq := by
            rw [hEqRange, hIneqRange]
    _ =
        dotProduct (problem.eqMultiplierBlock lam)
            (problem.eqConstraintBlock (problem.constraintMap x)) +
          dotProduct (problem.ineqMultiplierBlock lam)
            (problem.ineqConstraintBlock (problem.constraintMap x)) := by
            rw [← hEqDot, ← hIneqDot]

/-- Helper for Chapter12 Lemma 12.2.1: pairing the transported KKT stationarity equation with
`dk` and then using feasibility/complementary slackness yields the block-form multiplier
identity. -/
lemma stationarityPair_eq_negQuadratic_plus_blockConstraintDots
    (problem : StandardPenaltyProblem n m)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    dotProduct gk dk =
      -dotProduct dk (Matrix.toEuclideanLin Bk dk) +
        dotProduct (problem.eqMultiplierBlock lamk)
          (problem.eqConstraintBlock (problem.constraintMap xk)) +
        dotProduct (problem.ineqMultiplierBlock lamk)
          (problem.ineqConstraintBlock (problem.constraintMap xk)) := by
  have h_feas := h_kkt.feasible
  rw [WilsonHanPowellSubproblem.mem_iff] at h_feas
  rcases h_feas with ⟨h_eq_feas, _h_ineq_feas⟩
  have h_stationarity_pair :
      dotProduct gk dk + dotProduct dk (Matrix.toEuclideanLin Bk dk) =
        dotProduct (-problem.eqMultiplierBlock lamk)
            ((problem.eqJacobianBlock Ak).mulVec dk.ofLp) +
          dotProduct (-problem.ineqMultiplierBlock lamk)
            ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) := by
    -- Pair the vector stationarity equation with `dk` and move transposes across the dot product.
    have hpair := congrArg (fun z : Fin n → ℝ ↦ dotProduct z dk.ofLp) h_kkt.stationarity
    calc
      dotProduct gk dk + dotProduct dk (Matrix.toEuclideanLin Bk dk)
          = dotProduct (gk.ofLp + Bk.mulVec dk.ofLp) dk.ofLp := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
      _ =
          dotProduct
              (((problem.eqJacobianBlock Ak).transpose).mulVec (-problem.eqMultiplierBlock lamk) +
                ((problem.ineqJacobianBlock Ak).transpose).mulVec (-problem.ineqMultiplierBlock lamk))
              dk.ofLp := by
                simpa [StandardPenaltyProblem.wilsonHanPowellSubproblem] using hpair
      _ =
          dotProduct (((problem.eqJacobianBlock Ak).transpose).mulVec (-problem.eqMultiplierBlock lamk))
              dk.ofLp +
            dotProduct
              (((problem.ineqJacobianBlock Ak).transpose).mulVec (-problem.ineqMultiplierBlock lamk))
              dk.ofLp := by
                rw [add_dotProduct]
      _ =
          dotProduct (-problem.eqMultiplierBlock lamk) ((problem.eqJacobianBlock Ak).mulVec dk.ofLp) +
            dotProduct (-problem.ineqMultiplierBlock lamk) ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) := by
              congr 1
              · simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm,
                  mul_comm]
                rw [Finset.sum_comm]
              · simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm,
                  mul_comm]
                rw [Finset.sum_comm]
  have h_eq_block :
      dotProduct (-problem.eqMultiplierBlock lamk) ((problem.eqJacobianBlock Ak).mulVec dk.ofLp) =
        dotProduct (problem.eqMultiplierBlock lamk)
          (problem.eqConstraintBlock (problem.constraintMap xk)) := by
    have h_eq_value :
        (problem.eqJacobianBlock Ak).mulVec dk.ofLp =
          -problem.eqConstraintBlock (problem.constraintMap xk) := by
      -- Read the equality feasibility equation coordinatewise to solve for `Aeq d`.
      ext i
      have hcoord := congrArg (fun y : Fin problem.eqCount → ℝ ↦ y i) h_eq_feas
      have hcoord' :
          (problem.eqJacobianBlock Ak).mulVec dk.ofLp i +
              problem.eqConstraintBlock (problem.constraintMap xk) i = 0 := by
        simpa [StandardPenaltyProblem.wilsonHanPowellSubproblem,
          StandardPenaltyProblem.eqConstraintBlock, StandardPenaltyProblem.eqJacobianBlock,
          StandardPenaltyProblem.constraintMap, PiLp.toLp_apply] using hcoord
      exact eq_neg_iff_add_eq_zero.mpr hcoord'
    rw [h_eq_value]
    simp
  have h_ineq_block :
      dotProduct (-problem.ineqMultiplierBlock lamk) ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) =
        dotProduct (problem.ineqMultiplierBlock lamk)
          (problem.ineqConstraintBlock (problem.constraintMap xk)) := by
    have hcoord :
        ∀ i : Fin (m - problem.eqCount),
          (-problem.ineqMultiplierBlock lamk i) *
              ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) i =
            problem.ineqMultiplierBlock lamk i *
              problem.ineqConstraintBlock (problem.constraintMap xk) i := by
      intro i
      -- Complementary slackness converts the inequality Jacobian pairing into the constraint term.
      have hcomp := h_kkt.complementary_slackness i
      have hcomp' :
          (-problem.ineqMultiplierBlock lamk i) *
              (((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) i +
                problem.ineqConstraintBlock (problem.constraintMap xk) i) = 0 := by
        simpa [StandardPenaltyProblem.wilsonHanPowellSubproblem,
          StandardPenaltyProblem.ineqConstraintBlock, StandardPenaltyProblem.ineqJacobianBlock,
          StandardPenaltyProblem.constraintMap, PiLp.toLp_apply] using hcomp
      have hsum :
          (-problem.ineqMultiplierBlock lamk i) * ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) i +
              (-(problem.ineqMultiplierBlock lamk i) *
                problem.ineqConstraintBlock (problem.constraintMap xk) i) = 0 := by
        simpa [mul_add] using hcomp'
      have hneg :
          -(problem.ineqMultiplierBlock lamk i) *
              problem.ineqConstraintBlock (problem.constraintMap xk) i =
            -(problem.ineqMultiplierBlock lamk i *
              problem.ineqConstraintBlock (problem.constraintMap xk) i) := by
        ring
      rw [hneg] at hsum
      linarith
    calc
      dotProduct (-problem.ineqMultiplierBlock lamk) ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp)
          = ∑ i : Fin (m - problem.eqCount),
              (-problem.ineqMultiplierBlock lamk i) * ((problem.ineqJacobianBlock Ak).mulVec dk.ofLp) i := by
                simp [dotProduct]
      _ = ∑ i : Fin (m - problem.eqCount),
            problem.ineqMultiplierBlock lamk i *
              problem.ineqConstraintBlock (problem.constraintMap xk) i := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact hcoord i
      _ =
          dotProduct (problem.ineqMultiplierBlock lamk)
            (problem.ineqConstraintBlock (problem.constraintMap xk)) := by
              simp [dotProduct]
  -- Assemble the paired stationarity identity with the equality and inequality block rewrites.
  have h_block :
      dotProduct gk dk + dotProduct dk (Matrix.toEuclideanLin Bk dk) =
        dotProduct (problem.eqMultiplierBlock lamk)
            (problem.eqConstraintBlock (problem.constraintMap xk)) +
          dotProduct (problem.ineqMultiplierBlock lamk)
            (problem.ineqConstraintBlock (problem.constraintMap xk)) := by
    rw [h_stationarity_pair, h_eq_block, h_ineq_block]
  linarith

/-- Helper for Chapter12 Lemma 12.2.1: pairing the transported KKT stationarity equation with
`dk` rewrites `dotProduct gk dk` into the quadratic term plus `dotProduct lamk (c(xk))`. -/
lemma stationarityDot_eq_negQuadratic_plus_multiplierDotConstraint
    (problem : StandardPenaltyProblem n m)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    dotProduct gk dk =
      -dotProduct dk (Matrix.toEuclideanLin Bk dk) +
        dotProduct lamk (problem.constraintMap xk) := by
  -- Route correction: keep the KKT proof in block coordinates until feasibility and
  -- complementary slackness have removed the transported subproblem terms.
  calc
    dotProduct gk dk
        =
          -dotProduct dk (Matrix.toEuclideanLin Bk dk) +
            dotProduct (problem.eqMultiplierBlock lamk)
              (problem.eqConstraintBlock (problem.constraintMap xk)) +
            dotProduct (problem.ineqMultiplierBlock lamk)
              (problem.ineqConstraintBlock (problem.constraintMap xk)) :=
      stationarityPair_eq_negQuadratic_plus_blockConstraintDots
        problem xk dk gk Bk Ak lamk h_kkt
    _ =
        -dotProduct dk (Matrix.toEuclideanLin Bk dk) +
          dotProduct lamk (problem.constraintMap xk) := by
            simpa [add_assoc] using
              congrArg
                (fun t ↦ -dotProduct dk (Matrix.toEuclideanLin Bk dk) + t)
                (multiplierDotConstraint_eq_blockDotProducts problem xk lamk).symm

/-- Helper for Chapter12 Lemma 12.2.1: under the KKT and directional-derivative hypotheses, and for a
nonnegative penalty parameter `σ`, the canonical one-sided directional derivative of the
exact-penalty owner is bounded above by the source quadratic and multiplier expression. -/
theorem sqpPenaltyRightDeriv_le_of_satisfiesKKT
    (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (hσ_nonneg : 0 ≤ σ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk ≤
      -dotProduct dk (Matrix.toEuclideanLin Bk dk)
        - σ * (c⁽-⁾[problem] xk).l1Norm
        + dotProduct lamk (problem.constraintMap xk) := by
  have h_violation :=
    constraintViolationL1_hasOneSidedDerivAt_and_le_of_linearizedFeasible
      problem xk dk Ak h_constraint
      (StandardPenaltyProblem.linearizedConstraintValue_mem_feasibleConstraintSet_of_satisfiesKKT
        h_kkt)
  rcases h_violation with ⟨h_violation_dir, h_violation_bound⟩
  have h_objective_dir :
      HasOneSidedDirectionalDerivAt problem.objective (dotProduct gk dk) xk dk := by
    -- Reinterpret the smooth objective line derivative as a right directional derivative.
    simpa [HasOneSidedDirectionalDerivAt, HasLineDerivAt] using
      (show HasDerivWithinAt (fun t : ℝ ↦ problem.objective (xk + t • dk))
          (dotProduct gk dk) (Set.Ici 0) 0 from
        h_objective.hasDerivWithinAt)
  have h_penalty_explicit :
      HasOneSidedDirectionalDerivAt
        (problem.l1ExactPenalty σ)
        (dotProduct gk dk + σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk)
        xk
        dk := by
    -- Reuse the additive derivative assembly from the existence theorem, now keeping the value.
    rw [HasOneSidedDirectionalDerivAt] at h_objective_dir h_violation_dir ⊢
    convert h_objective_dir.add (h_violation_dir.const_mul σ) using 1
    · funext t
      simp [StandardPenaltyProblem.l1ExactPenalty_apply]
  have h_penalty_value :
      oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk =
        dotProduct gk dk + σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk :=
    h_penalty_explicit.oneSidedDirectionalDeriv_eq
  have h_scaled_violation :
      σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk ≤
        σ * (-(c⁽-⁾[problem] xk).l1Norm) :=
    mul_le_mul_of_nonneg_left h_violation_bound hσ_nonneg
  have h_stationarity :
      dotProduct gk dk =
        -dotProduct dk (Matrix.toEuclideanLin Bk dk) +
          dotProduct lamk (problem.constraintMap xk) :=
    stationarityDot_eq_negQuadratic_plus_multiplierDotConstraint
      problem xk dk gk Bk Ak lamk h_kkt
  calc
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk
        = dotProduct gk dk +
            σ * oneSidedDirectionalDeriv (fun x ↦ ‖c⁽-⁾[problem] x‖₁) xk dk := h_penalty_value
    _ ≤ dotProduct gk dk + σ * (-(c⁽-⁾[problem] xk).l1Norm) := by
          linarith
    _ = dotProduct gk dk - σ * (c⁽-⁾[problem] xk).l1Norm := by ring
    _ = -dotProduct dk (Matrix.toEuclideanLin Bk dk)
          - σ * (c⁽-⁾[problem] xk).l1Norm
          + dotProduct lamk (problem.constraintMap xk) := by
            linarith [h_stationarity]

/-- Chapter12 Lemma 12.2.1: under the hypotheses of the derivative bound above, if
`dkᵀ Bk dk > 0` and `σ ≥ ‖lamk‖∞`, then `dk` is a descent direction of the `L₁`
penalty function at `xk`. -/
theorem isOneSidedDescentDirection_sqpL1Penalty_of_satisfiesKKT
    (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk)
    (h_curvature : 0 < dotProduct dk (Matrix.toEuclideanLin Bk dk))
    (hσ : ‖lamk‖∞ ≤ σ) :
    IsOneSidedDescentDirection (problem.l1ExactPenalty σ) xk dk := by
  -- Route correction: the descent conclusion no longer waits on the unresolved nonsmooth-chain
  -- proof. Once the derivative existence/bound theorems above are available, the remaining work
  -- is the multiplier-vs-violation estimate plus the generic secant-quotient descent argument.
  have h_dir :
      HasOneSidedDirectionalDerivAt
        (problem.l1ExactPenalty σ)
        (oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk)
        xk
        dk :=
    sqpPenalty_hasOneSidedDirectionalDerivAt_of_satisfiesKKT
      problem σ xk dk gk Bk Ak lamk h_objective h_constraint h_kkt
  have h_multiplier_nonpos :
      ∀ i : Fin m, problem.eqCount ≤ i.1 → lamk i ≤ 0 :=
    sourceIneqMultiplier_nonpos_of_satisfiesKKT h_kkt
  have h_multiplier_bound :
      dotProduct lamk (problem.constraintMap xk) ≤
        ‖lamk‖∞ * (c⁽-⁾[problem] xk).l1Norm :=
    multiplierDotConstraint_le_mul_constraintViolationL1
      problem xk lamk h_multiplier_nonpos
  have h_violation_nonneg : 0 ≤ (c⁽-⁾[problem] xk).l1Norm := norm_nonneg _
  have h_multiplier_bound' :
      dotProduct lamk (problem.constraintMap xk) ≤
        σ * (c⁽-⁾[problem] xk).l1Norm := by
    calc
      dotProduct lamk (problem.constraintMap xk)
          ≤ ‖lamk‖∞ * (c⁽-⁾[problem] xk).l1Norm := h_multiplier_bound
      _ ≤ σ * (c⁽-⁾[problem] xk).l1Norm :=
          mul_le_mul_of_nonneg_right hσ h_violation_nonneg
  have h_deriv_bound :=
    sqpPenaltyRightDeriv_le_of_satisfiesKKT
      problem σ (le_trans (norm_nonneg _) hσ) xk dk gk Bk Ak lamk h_objective h_constraint h_kkt
  have h_deriv_neg :
      oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk < 0 := by
    linarith
  exact isOneSidedDescentDirection_of_hasOneSidedDirectionalDerivAt_neg h_dir h_deriv_neg

#print axioms linearizedConstraintValue
#print axioms StandardPenaltyProblem.eqMultiplierBlock
#print axioms StandardPenaltyProblem.ineqMultiplierBlock
#print axioms StandardPenaltyProblem.wilsonHanPowellSubproblem
#print axioms StandardPenaltyProblem.l1ExactPenalty
#print axioms sqpPenaltyPath

end
