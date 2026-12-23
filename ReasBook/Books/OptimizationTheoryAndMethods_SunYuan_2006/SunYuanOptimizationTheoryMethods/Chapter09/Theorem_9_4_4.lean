/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Algorithm_9_4_2
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_10
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_1
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_1
import SunYuanOptimizationTheoryMethods.Chapter09.Lemma_9_4_1
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_4_4.Run
import Mathlib.Order.Bounds.Basic

open Matrix

noncomputable section

section Chapter09Theorem944

variable {n me mi : ℕ}

-- Local declaration justification (source-local notation): this numbered item fixes one primal
-- Euclidean ambient space throughout, and exporting a public alias for that model would add no
-- reusable API beyond the source-facing theorem file.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): this file uses the Euclidean
-- equivalence only as a local bridge into the Chapter 8 constrained-problem API.
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ

-- Domain-style sampling:
-- * primary domain: quadratic programming, active-set methods, LICQ, and KKT points
-- * inspected owner declarations:
--   `ConstrainedOptimizationProblem.LicqAt` from `Chapter08.Definition_8_2_10`
--   `QuadraticProgram.toConstrainedOptimizationProblem_hasConstraintGradientsAt`
--   from `Chapter09.Theorem_9_1_1`
--   `ConstrainedOptimizationProblem.IsKKTPoint` from `Chapter08.Theorem_8_2_7`
--   `QuadraticProgram.multiplierVector` from `Chapter09.Theorem_9_2_1`
--   the Chapter 9 bridge `QuadraticProgram.toConstrainedOptimizationProblem`
-- * best owner abstractions:
--   `P.toConstrainedOptimizationProblem.LicqAt` is the canonical Chapter 8 owner for the LICQ
--   hypothesis, while the active-gradient `LinearIndepOn` condition is a source-facing bridge to
--   that owner, and `P.toConstrainedOptimizationProblem.IsKKTPoint` remains the KKT conclusion
--   owner
-- * source/core/bridge triage:
--   source-facing: the imported Algorithm 9.4.2 active-set surface and Theorem 9.4.4 itself
--   core/canonical: `LicqAt`, `LinearIndepOn`, and `IsKKTPoint`
--   bridge/view: `P.toConstrainedOptimizationProblem`, `pointEquiv`, and `multiplierVector`
-- * primitive data vs. derived API:
--   the Algorithm 9.4.2 iterates, working sets, and multiplier data live in the imported
--   source-facing run owner; the QP-side differentiability facts come from the affine
--   constraint bridge, and the KKT conclusion is derived API on top of the source-facing
--   run owner

namespace QuadraticProgram

/-- For a quadratic program, the source hypothesis that the active constraint normals are
linearly independent at `x` is exactly the canonical Chapter 8 LICQ owner at the corresponding
bridge point. The differentiability component of LICQ is automatic because the constraints of a
quadratic program are affine. -/
theorem licqAt_iff_linearlyIndependentActiveConstraints
    (P : QuadraticProgram n me mi) (x : Point) :
    P.toConstrainedOptimizationProblem.LicqAt (pointEquiv x) ↔
      LinearIndepOn ℝ
        (fun i : Fin (me + mi) ↦
          gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) x)
        (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv x)) := by
  constructor
  · intro hlicq
    simpa using hlicq.linearIndepOn
  · intro hlin
    refine
      { hasActiveConstraintGradientsAt :=
          (P.toConstrainedOptimizationProblem_hasConstraintGradientsAt
            x).hasActiveConstraintGradientsAt
        linearIndepOn := ?_ }
    simpa using hlin

/-- Helper for Chapter09 Theorem 9.4.4: every inequality index stored in the run's working set
at an active stage is active for the current iterate. -/
theorem workingSet_subset_activeSet_of_active
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1) :
    ∀ ⦃k : ℕ⦄, A.active k → ∀ ⦃i : Fin mi⦄, i ∈ A.workingSet k → i ∈ P.activeSet (A.x k)
  | 0, hactive, i, hi => by
      -- The initial working set is exactly the initial active set.
      simpa [A.workingSet_initial, A.x_initial] using hi
  | k + 1, hactiveNext, i, hi => by
      rcases (A.active_succ_iff k).1 hactiveNext with ⟨hactive, hnotTerm, hnotUnbounded⟩
      rcases A.stage k hactive with hstage | hunbounded
      · rcases hstage with
          ⟨hdirMem, _, hstationary, hinactive, hzeroBranch, hstepSize, hxNext, hfullStep,
            hpartialStep⟩
        by_cases hzero : A.direction k = 0
        · -- On a zero-direction nonterminal stage, Step 2 drops one working inequality and keeps
          -- the iterate fixed.
          rcases hzeroBranch hzero with hterm | hdrop
          · exact False.elim (hnotTerm ⟨hzero, hterm⟩)
          · have hiPrev : i ∈ A.workingSet k := by
              rw [hdrop.workingSet_eq] at hi
              exact (Finset.mem_erase.1 hi).2
            rw [hdrop.iterate_eq]
            exact workingSet_subset_activeSet_of_active P A hactive hiPrev
        · -- On a nonzero stage, old working inequalities stay active after the step, and a
          -- partial step adds one explicitly active entering inequality.
          have hdirEq := hdirMem.2
          by_cases hfull : A.stepSize k = 1
          · have hiPrev : i ∈ A.workingSet k := by
              simpa [hfullStep hzero hfull] using hi
            have hiActivePrev :
                (P.Aineq.mulVec (A.x k)) i = P.bineq i :=
              (P.mem_activeSet_iff (A.x k) i).1
                (workingSet_subset_activeSet_of_active P A hactive hiPrev)
            have hiDirZero : (P.Aineq.mulVec (A.direction k)) i = 0 := hdirEq i hiPrev
            refine (P.mem_activeSet_iff (A.x (k + 1)) i).2 ?_
            simp [hxNext hzero, Matrix.mulVec_add, Pi.add_apply, hfull,
              hiActivePrev,
              hiDirZero]
          · have hlt : A.stepSize k < 1 := by
              rcases (P.isActiveSetStepSize_iff (A.x k) (A.direction k) (A.stepSize k)).1
                  (hstepSize hzero) with
                ⟨hIoc, _, _⟩
              exact lt_of_le_of_ne hIoc.2 hfull
            have hentry := hpartialStep hzero hlt
            rw [hentry.workingSet_eq] at hi
            rcases Finset.mem_insert.1 hi with rfl | hiPrev
            · exact
                (P.mem_activeSet_iff (A.x (k + 1)) (A.enteringIndex k)).2 hentry.becomes_active
            · have hiActivePrev :
                  (P.Aineq.mulVec (A.x k)) i = P.bineq i :=
                (P.mem_activeSet_iff (A.x k) i).1
                  (workingSet_subset_activeSet_of_active P A hactive hiPrev)
              have hiDirZero : (P.Aineq.mulVec (A.direction k)) i = 0 := hdirEq i hiPrev
              refine (P.mem_activeSet_iff (A.x (k + 1)) i).2 ?_
              simp [hxNext hzero, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
                hiActivePrev,
                hiDirZero]
      · exact False.elim (hnotUnbounded hunbounded)

/-- Helper for Chapter09 Theorem 9.4.4: a terminated bounded-subproblem stage already satisfies
the Chapter 9 active-set KKT system, hence yields the Chapter 8 KKT conclusion for `P`. -/
theorem isKKTPoint_of_terminatedSolvedStage
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1) {k : ℕ}
    (hterm : A.terminatedAt k)
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k)) :
    P.toConstrainedOptimizationProblem.IsKKTPoint
      (pointEquiv (A.x k))
      (multiplierVector (A.eqMultiplier k, A.ineqMultiplier k)) := by
  rcases hterm with ⟨hactive, hzero, hworkingNonneg⟩
  rcases hstage with ⟨_, _, hstationary, hinactive, _, _, _, _, _⟩
  have hActiveKKT :
      P.SatisfiesActiveSetKKT (A.x k) (A.eqMultiplier k, A.ineqMultiplier k) := by
    refine (P.satisfiesActiveSetKKT_iff (A.x k) (A.eqMultiplier k, A.ineqMultiplier k)).2 ?_
    refine ⟨?_, ?_, ?_⟩
    · -- Rewrite the zero-direction stationarity equation into the active-set KKT owner form.
      ext j
      have hj := congrFun (hstationary hzero) j
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, add_comm, add_left_comm, add_assoc]
        using hj
    · -- The current iterate is feasible and satisfies all currently active inequalities as
      -- equalities.
      refine (P.mem_activeSetFeasibleSet_iff (A.x k) (A.x k)).2 ?_
      rcases (P.mem_feasibleSet_iff (A.x k)).1 (A.feasible k) with ⟨hEq, _⟩
      refine ⟨hEq, ?_⟩
      intro i hi
      exact (P.mem_activeSet_iff (A.x k) i).1 hi
    · -- Any inequality that is not active cannot belong to the working set, so its stored
      -- multiplier vanishes by the solved-stage inactive-support field.
      intro i hiInactive
      have hiNotWorking : i ∉ A.workingSet k := by
        intro hiWorking
        exact hiInactive (workingSet_subset_activeSet_of_active P A hactive hiWorking)
      exact hinactive hzero i hiNotWorking
  have hActiveDualNonneg :
      ∀ i : Fin mi, i ∈ P.activeSet (A.x k) → 0 ≤ A.ineqMultiplier k i := by
    intro i hiActive
    by_cases hiWorking : i ∈ A.workingSet k
    · exact hworkingNonneg i hiWorking
    · rw [hinactive hzero i hiWorking]
  -- Transfer the source active-set KKT package to the canonical Chapter 8 KKT owner.
  exact
    P.isKKTPoint_of_feasible_of_satisfiesActiveSetKKT
      (A.x k)
      (A.eqMultiplier k, A.ineqMultiplier k)
      (A.feasible k)
      hActiveKKT
      hActiveDualNonneg

/-- Helper for Chapter09 Theorem 9.4.4: a certificate direction with nonnegative inactive
directional derivatives generates a globally feasible ray from the current feasible iterate. -/
theorem feasible_add_smul_of_certificateDirection
    (P : QuadraticProgram n me mi) {x d : Point} {workingSet : Finset (Fin mi)}
    (hx : x ∈ P.feasibleSet)
    (hworking :
      ∀ ⦃i : Fin mi⦄, i ∈ workingSet → i ∈ P.activeSet x)
    (hd : d ∈ P.workingSetFeasibleDirections workingSet)
    (hinactive :
      ∀ i : Fin mi, i ∉ workingSet → 0 ≤ (P.Aineq.mulVec d) i)
    {t : ℝ} (ht : 0 ≤ t) :
    x + t • d ∈ P.feasibleSet := by
  rcases (P.mem_feasibleSet_iff x).1 hx with ⟨hEqX, hIneqX⟩
  rcases hd with ⟨hEqD, hIneqD⟩
  refine (P.mem_feasibleSet_iff (x + t • d)).2 ?_
  refine ⟨?_, ?_⟩
  · -- The equality constraints stay fixed because the certificate direction satisfies the
    -- working-set feasible-direction equations.
    ext i
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hEqX, hEqD]
  · -- Working inequalities stay active, while the inactive inequalities move in a
    -- nondecreasing feasible direction.
    intro i
    by_cases hi : i ∈ workingSet
    · have hiActive : i ∈ P.activeSet x := hworking hi
      have hiEq : (P.Aineq.mulVec x) i = P.bineq i :=
        (P.mem_activeSet_iff x i).1 hiActive
      have hiDir : (P.Aineq.mulVec d) i = 0 := hIneqD i hi
      have hrayEq : (P.Aineq.mulVec (x + t • d)) i = P.bineq i := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul, hiEq, hiDir]
      exact le_of_eq hrayEq.symm
    · have hrayIneq :
          P.bineq i ≤ (P.Aineq.mulVec x) i + t * (P.Aineq.mulVec d) i := by
        have hxIneq := hIneqX i
        have hdirNonneg := hinactive i hi
        nlinarith
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply] using hrayIneq

/-- Helper for Chapter09 Theorem 9.4.4: expanding `Q (x + t • d)` isolates the linear and
quadratic ray terms controlled by the source unbounded-stage certificate. -/
theorem objective_add_smul_eq
    (P : QuadraticProgram n me mi) (x d : Point) (t : ℝ) :
    P.objective (x + t • d) =
      P.objective x +
        t * (dotProduct (P.G.mulVec x) d + dotProduct P.g d) +
        (t ^ 2 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
  have hcross :
      dotProduct x (P.G.mulVec d) = dotProduct d (P.G.mulVec x) := by
    -- Symmetry of `G` lets the mixed quadratic terms share the same normal form.
    simpa [P.hG_symm.eq] using
      Matrix.dotProduct_transpose_mulVec P.G x d
  have hswap :
      dotProduct d (P.G.mulVec x) = dotProduct (P.G.mulVec x) d := by
    simp [dotProduct_comm]
  calc
    P.objective (x + t • d)
        = (1 / 2 : ℝ) *
            (dotProduct x (P.G.mulVec x) +
              t * dotProduct d (P.G.mulVec x) +
              t * (dotProduct (P.G.mulVec x) d + t * dotProduct d (P.G.mulVec d))) +
            (dotProduct P.g x + t * dotProduct P.g d) := by
              -- Expand the quadratic objective once, then separate the mixed terms.
              simp [QuadraticProgram.objective, Matrix.mulVec_add, Matrix.mulVec_smul,
                add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hcross, hswap]
    _ = P.objective x +
          t * (dotProduct (P.G.mulVec x) d + dotProduct P.g d) +
          (t ^ 2 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
          -- Normalizing the mixed terms leaves the source ray polynomial.
          rw [P.objective_eq, hswap]
          ring_nf

/-- Helper for Chapter09 Theorem 9.4.4: an active stage in the source unbounded branch already
forces the original quadratic program to be unbounded below on its feasible set. -/
theorem unboundedBelow_of_unboundedStage
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1) {k : ℕ}
    (hactive : A.active k)
    (hstage : ActiveSetMethod.UnboundedStage P (A.x k) (A.workingSet k)) :
    ¬ BddBelow (P.objective '' P.feasibleSet) := by
  rcases hstage with ⟨_, ⟨d, hd, hdescent, hinactive⟩⟩
  rw [not_bddBelow_iff]
  intro m
  set c : ℝ := dotProduct (P.G.mulVec (A.x k)) d + dotProduct P.g d
  set q : ℝ := dotProduct d (P.G.mulVec d)
  rcases hdescent with hqneg | ⟨hcneg, hqzero⟩
  · set a : ℝ := -q / 2 with haDef
    have ha : 0 < a := by
      -- A negative quadratic coefficient gives a positive downward curvature constant.
      dsimp [a]
      nlinarith [hqneg]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (P.objective (A.x k) - m) ((|c| + 1) / a))
    have hobjGap : P.objective (A.x k) - m < (N : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hN
    have hcurvGap : (|c| + 1) / a < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN
    have hNnonneg : 0 ≤ (N : ℝ) := by
      positivity
    have hlarge : |c| + 1 < a * (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hcurvGap ha
      have hdiv : a * ((|c| + 1) / a) = |c| + 1 := by
        field_simp [ha.ne']
      rw [hdiv] at hmul
      simpa [mul_assoc] using hmul
    have hlinear :
        c * (N : ℝ) ≤ |c| * (N : ℝ) := by
      exact mul_le_mul_of_nonneg_right (le_abs_self c) hNnonneg
    have habsPos : 0 < |c| + 1 := by
      positivity
    have hNpos : 0 < (N : ℝ) := by
      nlinarith [hlarge, habsPos]
    have hlargeMul : (|c| + 1) * (N : ℝ) < a * (N : ℝ) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hlarge hNpos
      simpa [pow_two, mul_assoc] using hmul
    have hdominating :
        |c| * (N : ℝ) - a * (N : ℝ) ^ 2 < -(N : ℝ) := by
      nlinarith [hlargeMul]
    have hpoly :
        P.objective (A.x k) + c * (N : ℝ) + ((N : ℝ) ^ 2 / 2) * q < m := by
      have hqRewrite : ((N : ℝ) ^ 2 / 2) * q = -(a * (N : ℝ) ^ 2) := by
        rw [haDef]
        rw [show q = -2 * a by
          dsimp [a]
          ring]
        ring
      rw [hqRewrite]
      have hupper :
          P.objective (A.x k) + c * (N : ℝ) - a * (N : ℝ) ^ 2 <
            P.objective (A.x k) - (N : ℝ) := by
        nlinarith [hlinear, hdominating]
      have hbelow : P.objective (A.x k) - (N : ℝ) < m := by
        nlinarith [hobjGap]
      linarith
    have hfeasible :
        A.x k + (N : ℝ) • d ∈ P.feasibleSet := by
      -- The certificate direction stays feasible for every nonnegative ray parameter.
      refine
        feasible_add_smul_of_certificateDirection
          P
          (A.feasible k)
          (fun {_} hi ↦ workingSet_subset_activeSet_of_active P A hactive hi)
          hd
          hinactive
          (by positivity)
    have hobjective :
        P.objective (A.x k + (N : ℝ) • d) =
          P.objective (A.x k) + c * (N : ℝ) + ((N : ℝ) ^ 2 / 2) * q := by
      simpa [c, q, add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using
        objective_add_smul_eq P (A.x k) d (N : ℝ)
    refine ⟨P.objective (A.x k + (N : ℝ) • d), ?_, ?_⟩
    · exact ⟨A.x k + (N : ℝ) • d, hfeasible, rfl⟩
    · rw [hobjective]
      exact hpoly
  · set a : ℝ := -c with haDef
    have ha : 0 < a := by
      -- In the zero-curvature branch, the certificate gives a strictly descending affine ray.
      dsimp [a]
      nlinarith [hcneg]
    obtain ⟨N, hN⟩ := exists_nat_gt ((P.objective (A.x k) - m) / a)
    have hobjGap : (P.objective (A.x k) - m) / a < (N : ℝ) := hN
    have hfeasible :
        A.x k + (N : ℝ) • d ∈ P.feasibleSet := by
      -- The same certificate direction yields a globally feasible affine ray.
      refine
        feasible_add_smul_of_certificateDirection
          P
          (A.feasible k)
          (fun {_} hi ↦ workingSet_subset_activeSet_of_active P A hactive hi)
          hd
          hinactive
          (by positivity)
    have hobjective :
        P.objective (A.x k + (N : ℝ) • d) =
          P.objective (A.x k) + c * (N : ℝ) + ((N : ℝ) ^ 2 / 2) * q := by
      simpa [c, q, add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using
        objective_add_smul_eq P (A.x k) d (N : ℝ)
    have hpoly :
        P.objective (A.x k) + c * (N : ℝ) + ((N : ℝ) ^ 2 / 2) * q < m := by
      have hscaled : P.objective (A.x k) - m < a * (N : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hobjGap ha
        have hdiv : a * ((P.objective (A.x k) - m) / a) = P.objective (A.x k) - m := by
          field_simp [ha.ne']
        rw [hdiv] at hmul
        simpa [mul_assoc] using hmul
      rw [hqzero]
      rw [show c = -a by
        rw [haDef]
        ring]
      nlinarith [hscaled]
    refine ⟨P.objective (A.x k + (N : ℝ) • d), ?_, ?_⟩
    · exact ⟨A.x k + (N : ℝ) • d, hfeasible, rfl⟩
    · rw [hobjective]
      exact hpoly

/-- Helper for Chapter09 Theorem 9.4.4: LICQ at an active stage bounds the number of working
inequalities by the ambient dimension `n`. -/
theorem workingSetCard_le_n_of_active
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k))))
    {k : ℕ} (hk : A.active k) :
    (A.workingSet k).card ≤ n := by
  let activeEmbedding :
      {i // i ∈ A.workingSet k} →
        {j // j ∈ P.toConstrainedOptimizationProblem.activeConstraintIndexSet
          (pointEquiv (A.x k))} :=
    fun i ↦
      ⟨Fin.natAdd me i.1, by
        have hiActive : i.1 ∈ P.activeSet (A.x k) :=
          workingSet_subset_activeSet_of_active P A hk i.2
        have hiEq :
            (P.Aineq.mulVec (A.x k)) i.1 = P.bineq i.1 :=
          (P.mem_activeSet_iff (A.x k) i.1).1 hiActive
        refine
          (P.toConstrainedOptimizationProblem.mem_activeConstraintIndexSet_iff
            (pointEquiv (A.x k)) (Fin.natAdd me i.1)).2 ?_
        refine Or.inr ?_
        constructor
        · simp [ConstrainedOptimizationProblem.ineqIndices,
            StandardConstrainedOptimizationProblem.ineqIndices,
            QuadraticProgram.toStandardConstrainedOptimizationProblem]
        · calc
            P.toConstrainedOptimizationProblem.constraint (Fin.natAdd me i.1)
                (pointEquiv (A.x k))
                = P.standardConstraint (Fin.natAdd me i.1)
                    (((EuclideanSpace.equiv (Fin n) ℝ).symm) (pointEquiv (A.x k))) := by
                      rfl
            _ = P.standardConstraint (Fin.natAdd me i.1) (A.x k) := by
                  exact congrArg (P.standardConstraint (Fin.natAdd me i.1))
                    (toLp_pointEquiv (A.x k))
            _ = (P.Aineq.mulVec (A.x k)) i.1 - P.bineq i.1 :=
                  P.standardConstraint_natAdd_eq i.1 (A.x k)
            _ = 0 := by rw [hiEq, sub_self]⟩
  have hactiveEmbedding_injective : Function.Injective activeEmbedding := by
    intro i j hij
    apply Subtype.ext
    simpa using (Fin.natAdd_inj me).1 (congrArg Subtype.val hij)
  have hactiveConstraintLin :
      LinearIndependent ℝ
        (fun j :
          {i // i ∈ P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (pointEquiv (A.x k))} ↦
          gradient (P.toConstrainedOptimizationProblem.euclideanConstraint j.1) (A.x k)) := by
    -- Expand the theorem hypothesis to the active-subtype family once.
    simpa [LinearIndepOn] using hlin k hk
  have hworkingConstraintLin_comp :
      LinearIndependent ℝ
        ((fun j :
          {i // i ∈ P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (pointEquiv (A.x k))} ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint j.1) (A.x k)) ∘
          activeEmbedding) :=
    hactiveConstraintLin.comp activeEmbedding hactiveEmbedding_injective
  have hworkingConstraintLin :
      LinearIndependent ℝ
        (fun i : {j // j ∈ A.workingSet k} ↦
          gradient
            (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i.1))
            (A.x k)) := by
    -- Restrict the active-gradient family to the working-set inequality block.
    convert hworkingConstraintLin_comp using 1
    funext i
    rfl
  have hworkingRowLin :
      LinearIndependent ℝ
        (fun i : {j // j ∈ A.workingSet k} ↦ WithLp.toLp 2 (P.Aineq i.1)) := by
    -- Rewrite the gradient family to the explicit stored inequality rows.
    simpa [P.toConstrainedOptimizationProblem_ineqConstraintGradient_eq] using
      hworkingConstraintLin
  have hcard :
      Fintype.card {i // i ∈ A.workingSet k} ≤ Module.finrank ℝ Point :=
    hworkingRowLin.fintype_card_le_finrank
  -- The subtype over a finset has cardinality equal to the finset card, and the Euclidean
  -- ambient space has dimension `n`.
  simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hcard

/-- Helper for Chapter09 Theorem 9.4.4: once boundedness rules out every active unbounded
stage from `k` onward, some zero-direction active stage appears within at most `n + 1`
further indices. -/
theorem existsZeroDirectionStage_le_add_of_noUnbounded
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k))))
    {k : ℕ} (hk : A.active k)
    (hNoUnbounded :
      ∀ ⦃j : ℕ⦄, k ≤ j → A.active j →
        ¬ ActiveSetMethod.UnboundedStage P (A.x j) (A.workingSet j)) :
    ∃ j : ℕ, k ≤ j ∧ j ≤ k + n + 1 ∧ A.active j ∧ A.direction j = 0 := by
  by_contra hNoZeroStage
  have hactiveRange : ∀ m : ℕ, m ≤ n + 1 → A.active (k + m) := by
    intro m hm
    induction m with
    | zero =>
        simpa using hk
    | succ m ihm =>
        have hm_le : m ≤ n + 1 := by omega
        have hactive : A.active (k + m) := ihm hm_le
        have hdir : A.direction (k + m) ≠ 0 := by
          intro hzero
          exact hNoZeroStage ⟨k + m, Nat.le_add_right k m, by simpa [Nat.add_assoc] using hm_le,
            hactive, hzero⟩
        have hnotStop :
            ¬ (A.direction (k + m) = 0 ∧
                ∀ i : Fin mi, i ∈ A.workingSet (k + m) → 0 ≤ A.ineqMultiplier (k + m) i) := by
          intro hstop
          exact hdir hstop.1
        have hnotUnbounded :
            ¬ ActiveSetMethod.UnboundedStage P (A.x (k + m)) (A.workingSet (k + m)) :=
          hNoUnbounded (Nat.le_add_right k m) hactive
        exact ((A.active_succ_iff (k + m)).2 ⟨hactive, hnotStop, hnotUnbounded⟩)
  have hdirRange :
      ∀ m : ℕ, m ≤ n + 1 → A.direction (k + m) ≠ 0 := by
    intro m hm hzero
    exact hNoZeroStage ⟨k + m, Nat.le_add_right k m, by simpa [Nat.add_assoc] using hm,
      hactiveRange m hm, hzero⟩
  have hcardStep :
      ∀ m : ℕ, m ≤ n →
        (A.workingSet (k + m)).card + 1 ≤ (A.workingSet (k + (m + 1))).card := by
    intro m hm
    have hactive : A.active (k + m) := hactiveRange m (Nat.le_trans hm (Nat.le_succ _))
    rcases A.stage (k + m) hactive with hstage | hunbounded
    · rcases hstage with
        ⟨_, _, _, _, _, hstepSize, _, hfullStep, hpartialStep⟩
      have hsolved :
          ActiveSetMethod.SolvedStage
            P
            (A.x (k + m))
            (A.workingSet (k + m))
            (A.workingSet (k + m + 1))
            (A.direction (k + m))
            (A.x (k + m + 1))
            (A.stepSize (k + m))
            (A.eqMultiplier (k + m))
            (A.ineqMultiplier (k + m))
            (A.enteringIndex (k + m))
            (A.leavingIndex (k + m)) := by
        exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption⟩
      have hdir : A.direction (k + m) ≠ 0 :=
        hdirRange m (Nat.le_trans hm (Nat.le_succ _))
      have hnotFull : A.stepSize (k + m) ≠ 1 := by
        intro hfull
        have hzeroNext :=
          A.fullStep_returns_zeroDirection (k + m) hactive hsolved hdir hfull
        exact (hdirRange (m + 1) (Nat.succ_le_succ hm)) hzeroNext
      have hlt : A.stepSize (k + m) < 1 := by
        rcases (P.isActiveSetStepSize_iff
            (A.x (k + m)) (A.direction (k + m)) (A.stepSize (k + m))).1
            (hstepSize hdir) with ⟨hIoc, _, _⟩
        exact lt_of_le_of_ne hIoc.2 hnotFull
      have hentry := hpartialStep hdir hlt
      -- Every nonzero non-full step inserts a fresh working inequality.
      have hcardEq :
          (A.workingSet (k + (m + 1))).card = (A.workingSet (k + m)).card + 1 := by
        calc
          (A.workingSet (k + (m + 1))).card
              = (insert (A.enteringIndex (k + m)) (A.workingSet (k + m))).card := by
                  simpa [Nat.add_assoc] using congrArg Finset.card hentry.workingSet_eq
          _ = (A.workingSet (k + m)).card + 1 := by
                simpa using Finset.card_insert_of_notMem hentry.entering_not_mem
      exact le_of_eq hcardEq.symm
    · exact False.elim (hNoUnbounded (Nat.le_add_right k m) hactive hunbounded)
  have hcardGrowth :
      ∀ m : ℕ, m ≤ n + 1 → (A.workingSet k).card + m ≤ (A.workingSet (k + m)).card := by
    intro m hm
    induction m with
    | zero =>
        simp
    | succ m ihm =>
        have hm_le : m ≤ n := by omega
        have hprev : (A.workingSet k).card + m ≤ (A.workingSet (k + m)).card := ihm
          (by omega)
        have hstep :
            (A.workingSet (k + m)).card + 1 ≤ (A.workingSet (k + (m + 1))).card :=
          hcardStep m hm_le
        omega
  have hactiveLast : A.active (k + (n + 1)) := hactiveRange (n + 1) le_rfl
  have hboundLast :
      (A.workingSet (k + (n + 1))).card ≤ n :=
    workingSetCard_le_n_of_active P A hlin hactiveLast
  have hgrowthLast :
      (A.workingSet k).card + (n + 1) ≤ (A.workingSet (k + (n + 1))).card :=
    hcardGrowth (n + 1) le_rfl
  have htooLarge : n + 1 ≤ (A.workingSet (k + (n + 1))).card := by
    have hnonneg : n + 1 ≤ (A.workingSet k).card + (n + 1) := by omega
    exact le_trans hnonneg hgrowthLast
  have : n + 1 ≤ n := le_trans htooLarge hboundLast
  omega

/-- Helper for Chapter09 Theorem 9.4.4: if two active stages share the same working set, then
their iterate difference satisfies the earlier stage's working-set feasible-direction equations. -/
theorem sub_mem_workingSetFeasibleDirections_of_sameWorkingSet
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    {k ℓ : ℕ} (hk : A.active k) (hℓ : A.active ℓ)
    (hws : A.workingSet ℓ = A.workingSet k) :
    A.x ℓ - A.x k ∈ P.workingSetFeasibleDirections (A.workingSet k) := by
  rcases (P.mem_feasibleSet_iff (A.x k)).1 (A.feasible k) with ⟨hEqK, _⟩
  rcases (P.mem_feasibleSet_iff (A.x ℓ)).1 (A.feasible ℓ) with ⟨hEqL, _⟩
  refine ⟨?_, ?_⟩
  · -- Both iterates satisfy the equality constraints, so their difference lies in the nullspace.
    ext i
    simp [Matrix.mulVec_sub, hEqK, hEqL]
  · intro i hi
    -- A shared working inequality is active at both stages, so its directional residual vanishes.
    have hiK : i ∈ P.activeSet (A.x k) :=
      workingSet_subset_activeSet_of_active P A hk hi
    have hiL : i ∈ P.activeSet (A.x ℓ) := by
      have hi' : i ∈ A.workingSet ℓ := by simpa [hws] using hi
      exact workingSet_subset_activeSet_of_active P A hℓ hi'
    have hEqK' : (P.Aineq.mulVec (A.x k)) i = P.bineq i :=
      (P.mem_activeSet_iff (A.x k) i).1 hiK
    have hEqL' : (P.Aineq.mulVec (A.x ℓ)) i = P.bineq i :=
      (P.mem_activeSet_iff (A.x ℓ) i).1 hiL
    simp [Matrix.mulVec_sub, hEqK', hEqL']

/-- Helper for Chapter09 Theorem 9.4.4: a solved zero-direction stage minimizes the objective
among all later active iterates with the same working set. -/
theorem objective_le_of_zeroDirection_sameWorkingSet
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    {k ℓ : ℕ}
    (hk : A.active k)
    (hℓ : A.active ℓ)
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k))
    (hzero : A.direction k = 0)
    (hws : A.workingSet ℓ = A.workingSet k) :
    P.objective (A.x k) ≤ P.objective (A.x ℓ) := by
  let d : Point := A.x ℓ - A.x k
  have hd :
      d ∈ P.workingSetFeasibleDirections (A.workingSet k) :=
    sub_mem_workingSetFeasibleDirections_of_sameWorkingSet P A hk hℓ hws
  have hsolve :
      P.solvesWorkingSetSubproblem (A.x k) (A.workingSet k) (A.direction k) :=
    hstage.2.1
  have hsubproblemNonneg :
      0 ≤ P.workingSetSubproblemObjective (A.x k) d := by
    have hmin :=
      (P.solvesWorkingSetSubproblem_iff (A.x k) (A.workingSet k) (A.direction k)).1 hsolve
    rw [isMinOn_iff] at hmin
    have hzeroLe := hmin d hd
    simpa [d, hzero, QuadraticProgram.workingSetSubproblemObjective] using hzeroLe
  have hobjectiveExpand :
      P.objective (A.x ℓ) =
        P.objective (A.x k) + P.workingSetSubproblemObjective (A.x k) d := by
    -- Rewrite the later iterate as a unit step from the earlier one and collapse the ray formula.
    calc
      P.objective (A.x ℓ)
          = P.objective (A.x k + (1 : ℝ) • d) := by
              simp [d]
      _ = P.objective (A.x k) +
            (dotProduct (P.G.mulVec (A.x k)) d + dotProduct P.g d) +
            ((1 : ℝ) ^ 2 / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
            simpa using objective_add_smul_eq P (A.x k) d (1 : ℝ)
      _ = P.objective (A.x k) + P.workingSetSubproblemObjective (A.x k) d := by
            rw [QuadraticProgram.workingSetSubproblemObjective]
            ring
  linarith

/-- Helper for Chapter09 Theorem 9.4.4: a solved working-set subproblem has objective value at
most the zero feasible direction value, hence at most `0`. -/
theorem workingSetSubproblemObjective_nonpos_of_solution
    (P : QuadraticProgram n me mi) {x : Point} {workingSet : Finset (Fin mi)} {d : Point}
    (hsolve : P.solvesWorkingSetSubproblem x workingSet d) :
    P.workingSetSubproblemObjective x d ≤ 0 := by
  have hzero :
      (0 : Point) ∈ P.workingSetFeasibleDirections workingSet := by
    -- The zero direction satisfies every linearized working-set equation.
    simp [QuadraticProgram.workingSetFeasibleDirections]
  have hmin :
      P.workingSetSubproblemObjective x d ≤
        P.workingSetSubproblemObjective x (0 : Point) := by
    -- Compare the minimizer against the canonical feasible direction `0`.
    exact
      (isMinOn_iff.mp <| (P.solvesWorkingSetSubproblem_iff x workingSet d).1 hsolve)
        (0 : Point) hzero
  simpa [QuadraticProgram.workingSetSubproblemObjective] using hmin

/-- Helper for Chapter09 Theorem 9.4.4: on every active solved stage that has not yet
terminated, the quadratic objective cannot increase. -/
theorem objective_nonincreasing_of_activeSolvedStage
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    {k : ℕ} (hk : A.active k)
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k))
    (hnotTerm : ¬ A.terminatedAt k) :
    P.objective (A.x (k + 1)) ≤ P.objective (A.x k) := by
  rcases hstage with
    ⟨hdirMem, hsolve, hstationary, hinactive, hzeroBranch, hstepSize, hxNext, hfullStep,
      hpartialStep⟩
  by_cases hzero : A.direction k = 0
  · rcases hzeroBranch hzero with hterm | hdrop
    · exact False.elim (hnotTerm ⟨hk, hzero, hterm⟩)
    · -- A Step-2 drop keeps the iterate fixed, so the objective stays unchanged.
      simp [hdrop.iterate_eq]
  · have hsubproblem :
        P.workingSetSubproblemObjective (A.x k) (A.direction k) ≤ 0 :=
      workingSetSubproblemObjective_nonpos_of_solution P hsolve
    have hcurvature :
        0 ≤ dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
      -- Positive semidefiniteness controls the quadratic term in the ray expansion.
      simpa using hG.dotProduct_mulVec_nonneg (A.direction k)
    rcases (P.isActiveSetStepSize_iff
        (A.x k) (A.direction k) (A.stepSize k)).1 (hstepSize hzero) with
      ⟨hIoc, hfeasible, hmaximal⟩
    have hstep_nonneg : 0 ≤ A.stepSize k := le_of_lt hIoc.1
    have hstep_le_one : A.stepSize k ≤ 1 := hIoc.2
    have hdelta :
        A.stepSize k *
            (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
              dotProduct P.g (A.direction k)) +
          ((A.stepSize k) ^ 2 / 2 : ℝ) *
            dotProduct (A.direction k) (P.G.mulVec (A.direction k)) ≤
          0 := by
      have hsubproblem' :
          dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
              dotProduct P.g (A.direction k) +
              (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k)) ≤
            0 := by
        simpa [QuadraticProgram.workingSetSubproblemObjective] using hsubproblem
      have hscaled :
          A.stepSize k *
              (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
                dotProduct P.g (A.direction k) +
                (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k))) ≤
            0 := by
        -- Scaling a nonpositive full-step value by the nonnegative step size preserves
        -- nonpositivity.
        nlinarith
      have hcorrection :
          (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) *
              dotProduct (A.direction k) (P.G.mulVec (A.direction k)) ≤
            0 := by
        -- The semidefinite curvature term cannot hurt because `0 ≤ α ≤ 1`.
        have hfactor_nonpos : (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) ≤ 0 := by
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg hfactor_nonpos hcurvature
      -- The actual step uses `0 < α ≤ 1`, so its objective change is bounded by the full-step
      -- working-set subproblem value.
      have hdecomp :
          A.stepSize k *
              (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
                dotProduct P.g (A.direction k)) +
            ((A.stepSize k) ^ 2 / 2 : ℝ) *
              dotProduct (A.direction k) (P.G.mulVec (A.direction k)) =
          A.stepSize k *
              (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
                dotProduct P.g (A.direction k) +
                (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k))) +
            (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) *
              dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
        ring
      rw [hdecomp]
      exact add_nonpos hscaled hcorrection
    calc
      P.objective (A.x (k + 1))
          = P.objective (A.x k) +
              A.stepSize k *
                (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
                  dotProduct P.g (A.direction k)) +
              ((A.stepSize k) ^ 2 / 2 : ℝ) *
                dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
              -- Expand the next iterate along the Step-3 search ray once.
              rw [hxNext hzero]
              simpa using objective_add_smul_eq P (A.x k) (A.direction k) (A.stepSize k)
      _ ≤ P.objective (A.x k) := by
            linarith [hdelta]

/-- Helper for Chapter09 Theorem 9.4.4: if an active solved stage attains a strictly negative
working-set subproblem value at its chosen direction, then the Step-3 update strictly lowers the
quadratic objective. -/
theorem objective_strictDecrease_of_activeSolvedStage_of_negativeSubproblem
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    {k : ℕ}
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k))
    (hnegative :
      P.workingSetSubproblemObjective (A.x k) (A.direction k) < 0) :
    P.objective (A.x (k + 1)) < P.objective (A.x k) := by
  rcases hstage with
    ⟨_, _, _, _, _, hstepSize, hxNext, _, _⟩
  have hdir : A.direction k ≠ 0 := by
    -- A strictly negative subproblem value rules out the zero feasible direction.
    intro hzero
    rw [hzero, QuadraticProgram.workingSetSubproblemObjective] at hnegative
    simp at hnegative
  have hcurvature :
      0 ≤ dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
    -- Positive semidefiniteness controls the quadratic ray coefficient.
    simpa using hG.dotProduct_mulVec_nonneg (A.direction k)
  rcases (P.isActiveSetStepSize_iff
      (A.x k) (A.direction k) (A.stepSize k)).1 (hstepSize hdir) with
    ⟨hIoc, _, _⟩
  have hstep_pos : 0 < A.stepSize k := hIoc.1
  have hstep_le_one : A.stepSize k ≤ 1 := hIoc.2
  have hnegative' :
      dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
          dotProduct P.g (A.direction k) +
          (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k)) <
        0 := by
    -- Rewrite the strict negativity on the working-set model into the ray polynomial.
    simpa [QuadraticProgram.workingSetSubproblemObjective] using hnegative
  have hscaled :
      A.stepSize k *
          (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
            dotProduct P.g (A.direction k) +
            (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k))) <
        0 := by
    -- Scaling a strictly negative full-step value by the positive Step-3 step size keeps it
    -- strictly negative.
    nlinarith
  have hcorrection :
      (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) *
          dotProduct (A.direction k) (P.G.mulVec (A.direction k)) ≤
        0 := by
    -- The semidefinite curvature correction is nonpositive because `0 < α ≤ 1`.
    have hfactor_nonpos : (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) ≤ 0 := by
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hfactor_nonpos hcurvature
  have hdelta :
      A.stepSize k *
          (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
            dotProduct P.g (A.direction k)) +
        ((A.stepSize k) ^ 2 / 2 : ℝ) *
          dotProduct (A.direction k) (P.G.mulVec (A.direction k)) <
      0 := by
    -- Decompose the actual-step objective change into the scaled full-step value plus the
    -- nonpositive curvature correction.
    have hdecomp :
        A.stepSize k *
            (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
              dotProduct P.g (A.direction k)) +
          ((A.stepSize k) ^ 2 / 2 : ℝ) *
            dotProduct (A.direction k) (P.G.mulVec (A.direction k)) =
        A.stepSize k *
            (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
              dotProduct P.g (A.direction k) +
              (1 / 2 : ℝ) * dotProduct (A.direction k) (P.G.mulVec (A.direction k))) +
          (((A.stepSize k) ^ 2 - A.stepSize k) / 2 : ℝ) *
            dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
      ring
    rw [hdecomp]
    have hsum := add_lt_add_of_lt_of_le hscaled hcorrection
    simpa using hsum
  calc
    P.objective (A.x (k + 1))
        = P.objective (A.x k) +
            A.stepSize k *
              (dotProduct (P.G.mulVec (A.x k)) (A.direction k) +
                dotProduct P.g (A.direction k)) +
            ((A.stepSize k) ^ 2 / 2 : ℝ) *
              dotProduct (A.direction k) (P.G.mulVec (A.direction k)) := by
            -- Expand the Step-3 iterate once along the chosen search ray.
            rw [hxNext hdir]
            simpa using objective_add_smul_eq P (A.x k) (A.direction k) (A.stepSize k)
    _ < P.objective (A.x k) := by
          linarith

/-- Helper for Chapter09 Theorem 9.4.4: differentiating an equality-block constraint along a
direction recovers the corresponding `Aeq` row product. -/
lemma eqConstraintDerivative_eq_rowMulVec
    (P : QuadraticProgram n me mi) (x d : Point) (i : Fin me) :
    fderiv ℝ (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i)) x d =
      (P.Aeq.mulVec d) i := by
  -- Rewrite the Euclidean derivative through the explicit row gradient.
  calc
    fderiv ℝ (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i)) x d
        = inner ℝ
            (gradient
              (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i))
              x)
            d := by
              exact
                (_root_.inner_gradient_left :
                  inner ℝ
                      (gradient
                        (P.toConstrainedOptimizationProblem.euclideanConstraint
                          (Fin.castAdd mi i))
                        x)
                      d =
                    fderiv ℝ
                      (P.toConstrainedOptimizationProblem.euclideanConstraint
                        (Fin.castAdd mi i))
                      x d).symm
    _ = inner ℝ (WithLp.toLp 2 (P.Aeq i)) d := by
          rw [P.toConstrainedOptimizationProblem_eqConstraintGradient_eq]
    _ = (P.Aeq.mulVec d) i := by
          calc
            inner ℝ (WithLp.toLp 2 (P.Aeq i)) d = dotProduct d (P.Aeq i) := by
              simpa using
                (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 (P.Aeq i)) d)
            _ = dotProduct (P.Aeq i) d := by
              rw [dotProduct_comm]
            _ = (P.Aeq.mulVec d) i := by
              rfl

/-- Helper for Chapter09 Theorem 9.4.4: differentiating an inequality-block constraint along a
direction recovers the corresponding `Aineq` row product. -/
lemma ineqConstraintDerivative_eq_rowMulVec
    (P : QuadraticProgram n me mi) (x d : Point) (i : Fin mi) :
    fderiv ℝ (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i)) x d =
      (P.Aineq.mulVec d) i := by
  -- Rewrite the Euclidean derivative through the explicit inequality-row gradient.
  calc
    fderiv ℝ (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i)) x d
        = inner ℝ
            (gradient
              (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i))
              x)
            d := by
              exact
                (_root_.inner_gradient_left :
                  inner ℝ
                      (gradient
                        (P.toConstrainedOptimizationProblem.euclideanConstraint
                          (Fin.natAdd me i))
                        x)
                      d =
                    fderiv ℝ
                      (P.toConstrainedOptimizationProblem.euclideanConstraint
                        (Fin.natAdd me i))
                      x d).symm
    _ = inner ℝ (WithLp.toLp 2 (P.Aineq i)) d := by
          rw [P.toConstrainedOptimizationProblem_ineqConstraintGradient_eq]
    _ = (P.Aineq.mulVec d) i := by
          calc
            inner ℝ (WithLp.toLp 2 (P.Aineq i)) d = dotProduct d (P.Aineq i) := by
              simpa using
                (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 (P.Aineq i)) d)
            _ = dotProduct (P.Aineq i) d := by
              rw [dotProduct_comm]
            _ = (P.Aineq.mulVec d) i := by
              rfl

/-- Helper for Chapter09 Theorem 9.4.4: a negative linear coefficient and a nonnegative
quadratic coefficient admit a positive scaling that keeps the quadratic ray polynomial negative. -/
theorem existsPosSmul_makesLinearQuadratic_negative
    {c q : ℝ} (hc : c < 0) (hq : 0 ≤ q) :
    ∃ ε > 0, ε * c + ((ε ^ 2) / 2 : ℝ) * q < 0 := by
  let ε : ℝ := -c / (q + 1)
  have hden : 0 < q + 1 := by
    linarith
  have hε : 0 < ε := by
    -- Choose the standard small positive scaling `-c / (q + 1)`.
    dsimp [ε]
    exact div_pos (by linarith) hden
  refine ⟨ε, hε, ?_⟩
  have hrewrite :
      ε * c + ((ε ^ 2) / 2 : ℝ) * q =
        -(c ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2) := by
    -- Normalizing the chosen scaling exposes a manifestly negative rational form.
    dsimp [ε]
    field_simp [hden.ne']
    ring
  rw [hrewrite]
  have hnum : 0 < c ^ 2 * (q + 2) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (ne_of_lt hc)
    have hq2 : 0 < q + 2 := by
      linarith
    exact mul_pos hc2 hq2
  have hdenPos : 0 < 2 * (q + 1) ^ 2 := by
    positivity
  have hfracPos : 0 < (c ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2) := by
    exact div_pos hnum hdenPos
  have hneg :
      -(c ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2) < 0 := by
    have hrewriteNeg :
        -(c ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2) =
          -((c ^ 2 * (q + 2)) / (2 * (q + 1) ^ 2)) := by
      ring
    rw [hrewriteNeg]
    linarith
  simpa [hrewrite] using hneg

/-- Helper for Chapter09 Theorem 9.4.4: LICQ at a zero-direction drop stage provides a reduced
working-set feasible direction that releases exactly the dropped inequality. -/
theorem releaseDirection_of_zeroDirectionDrop
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    {k : ℕ} (hk : A.active k)
    (hdrop :
      ZeroDirectionDropState
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.x k)
        (A.x (k + 1))
        (A.ineqMultiplier k)
        (A.leavingIndex k))
    (hlink :
      LinearIndepOn ℝ
        (fun i : Fin (me + mi) ↦
          gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
        (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k)))) :
    ∃ d : Point,
      d ∈ P.workingSetFeasibleDirections (A.workingSet (k + 1)) ∧
      (P.Aineq.mulVec d) (A.leavingIndex k) = 1 := by
  let problem := P.toConstrainedOptimizationProblem
  have hlicq : problem.LicqAt (pointEquiv (A.x k)) := by
    -- Convert the source linear-independence hypothesis to the canonical Chapter 8 LICQ owner.
    exact (P.licqAt_iff_linearlyIndependentActiveConstraints (A.x k)).2 hlink
  obtain ⟨rightInverse, hRightInverse⟩ :=
    ConstrainedOptimizationProblem.activeEuclideanConstraintDerivative_hasRightInverse_of_licq
      problem
      (pointEquiv (A.x k))
      hlicq
  have hactiveEq :
      ∀ i : Fin me,
        Fin.castAdd mi i ∈ problem.activeConstraintIndexSet (pointEquiv (A.x k)) := by
    intro i
    -- Every equality index is active by definition.
    refine (problem.mem_activeConstraintIndexSet_iff (pointEquiv (A.x k)) (Fin.castAdd mi i)).2 ?_
    refine Or.inl ?_
    simp [ConstrainedOptimizationProblem.eqIndices,
      StandardConstrainedOptimizationProblem.eqIndices,
      QuadraticProgram.toStandardConstrainedOptimizationProblem]
  have hactiveIneqOfWorking :
      ∀ {i : Fin mi}, i ∈ A.workingSet k →
        Fin.natAdd me i ∈ problem.activeConstraintIndexSet (pointEquiv (A.x k)) := by
    intro i hi
    -- A working inequality at an active stage is active for the current iterate.
    have hiActive : i ∈ P.activeSet (A.x k) :=
      workingSet_subset_activeSet_of_active P A hk hi
    have hiEq : (P.Aineq.mulVec (A.x k)) i = P.bineq i :=
      (P.mem_activeSet_iff (A.x k) i).1 hiActive
    refine (problem.mem_activeConstraintIndexSet_iff (pointEquiv (A.x k)) (Fin.natAdd me i)).2 ?_
    refine Or.inr ?_
    constructor
    · simp [ConstrainedOptimizationProblem.ineqIndices,
        StandardConstrainedOptimizationProblem.ineqIndices,
        QuadraticProgram.toStandardConstrainedOptimizationProblem]
    · calc
        problem.constraint (Fin.natAdd me i) (pointEquiv (A.x k))
            = P.standardConstraint (Fin.natAdd me i)
                (((EuclideanSpace.equiv (Fin n) ℝ).symm) (pointEquiv (A.x k))) := by
                  rfl
        _ = P.standardConstraint (Fin.natAdd me i) (A.x k) := by
              exact congrArg (P.standardConstraint (Fin.natAdd me i)) (toLp_pointEquiv (A.x k))
        _ = (P.Aineq.mulVec (A.x k)) i - P.bineq i := P.standardConstraint_natAdd_eq i (A.x k)
        _ = 0 := by
              rw [hiEq, sub_self]
  have hcastAdd_ne_leaving :
      ∀ i : Fin me, Fin.castAdd mi i ≠ Fin.natAdd me (A.leavingIndex k) := by
    intro i hEq
    have hlt : (Fin.castAdd mi i : Fin (me + mi)).1 < me := by
      simp [Fin.castAdd]
    have hge : me ≤ (Fin.natAdd me (A.leavingIndex k) : Fin (me + mi)).1 := by
      simp [Fin.natAdd]
    have hval : (Fin.castAdd mi i : Fin (me + mi)).1 =
        (Fin.natAdd me (A.leavingIndex k) : Fin (me + mi)).1 := congrArg Fin.val hEq
    omega
  let u :
      ({i // i ∈ problem.activeConstraintIndexSet (pointEquiv (A.x k))} → ℝ) :=
    fun j ↦ if j.1 = Fin.natAdd me (A.leavingIndex k) then 1 else 0
  let d : Point := rightInverse u
  refine ⟨d, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext i
      -- The prescribed active-constraint derivative vanishes on every equality index.
      have hcoord :
          fderiv ℝ (problem.euclideanConstraint (Fin.castAdd mi i)) (A.x k) d = 0 := by
        have hraw :=
          ConstrainedOptimizationProblem.activeEuclideanConstraintDerivative_rightInverse_apply
            problem
            (pointEquiv (A.x k))
            rightInverse
            hRightInverse
            u
            ⟨Fin.castAdd mi i, hactiveEq i⟩
        have huZero : u ⟨Fin.castAdd mi i, hactiveEq i⟩ = 0 := by
          dsimp [u]
          rw [if_neg (hcastAdd_ne_leaving i)]
        simpa [d, QuadraticProgram.pointEquiv_toLp, huZero] using hraw
      calc
        (P.Aeq.mulVec d) i
            = fderiv ℝ (problem.euclideanConstraint (Fin.castAdd mi i)) (A.x k) d := by
                symm
                simpa [problem, d] using eqConstraintDerivative_eq_rowMulVec P (A.x k) d i
        _ = 0 := hcoord
    · intro i hi
      -- The prescribed active-constraint derivative also vanishes on the retained working
      -- inequalities.
      have hiPrev : i ∈ A.workingSet k := by
        rw [hdrop.workingSet_eq] at hi
        exact (Finset.mem_erase.1 hi).2
      have hiNe : i ≠ A.leavingIndex k := by
        rw [hdrop.workingSet_eq] at hi
        exact (Finset.mem_erase.1 hi).1
      have hcoord :
          fderiv ℝ (problem.euclideanConstraint (Fin.natAdd me i)) (A.x k) d = 0 := by
        have hraw :=
          ConstrainedOptimizationProblem.activeEuclideanConstraintDerivative_rightInverse_apply
            problem
            (pointEquiv (A.x k))
            rightInverse
            hRightInverse
            u
            ⟨Fin.natAdd me i, hactiveIneqOfWorking hiPrev⟩
        have huZero : u ⟨Fin.natAdd me i, hactiveIneqOfWorking hiPrev⟩ = 0 := by
          dsimp [u]
          rw [if_neg]
          exact fun hEq ↦ hiNe ((Fin.natAdd_inj me).1 hEq)
        simpa [d, QuadraticProgram.pointEquiv_toLp, huZero] using hraw
      calc
        (P.Aineq.mulVec d) i
            = fderiv ℝ (problem.euclideanConstraint (Fin.natAdd me i)) (A.x k) d := by
                symm
                simpa [problem, d] using ineqConstraintDerivative_eq_rowMulVec P (A.x k) d i
        _ = 0 := hcoord
  · -- The dropped inequality receives derivative coordinate `1`.
    have hraw :=
      ConstrainedOptimizationProblem.activeEuclideanConstraintDerivative_rightInverse_apply
        problem
        (pointEquiv (A.x k))
        rightInverse
        hRightInverse
        u
        ⟨Fin.natAdd me (A.leavingIndex k), hactiveIneqOfWorking hdrop.leaving_mem⟩
    have huOne :
        u ⟨Fin.natAdd me (A.leavingIndex k), hactiveIneqOfWorking hdrop.leaving_mem⟩ = 1 := by
      dsimp [u]
      rw [if_pos rfl]
    have hcoord :
        fderiv ℝ
            (problem.euclideanConstraint (Fin.natAdd me (A.leavingIndex k)))
            (A.x k)
            d =
          1 := by
      simpa [d, QuadraticProgram.pointEquiv_toLp, huOne] using hraw
    calc
      (P.Aineq.mulVec d) (A.leavingIndex k)
          = fderiv ℝ
              (problem.euclideanConstraint (Fin.natAdd me (A.leavingIndex k)))
              (A.x k)
              d := by
                  symm
                  simpa [problem, d] using
                    ineqConstraintDerivative_eq_rowMulVec P (A.x k) d (A.leavingIndex k)
      _ = 1 := hcoord

/-- Helper for Chapter09 Theorem 9.4.4: pairing zero-direction stationarity with a release
direction leaves only the dropped multiplier in the linear term. -/
theorem releaseDirection_linearPart_eq_leavingMultiplier
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    {k : ℕ}
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k))
    (hzero : A.direction k = 0)
    (hdrop :
      ZeroDirectionDropState
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.x k)
        (A.x (k + 1))
        (A.ineqMultiplier k)
        (A.leavingIndex k))
    {d : Point}
    (hd : d ∈ P.workingSetFeasibleDirections (A.workingSet (k + 1)))
    (hleaving : (P.Aineq.mulVec d) (A.leavingIndex k) = 1) :
    dotProduct (P.G.mulVec (A.x (k + 1))) d + dotProduct P.g d =
      A.ineqMultiplier k (A.leavingIndex k) := by
  rcases hstage with
    ⟨_, _, hstationary, hinactive, _, _, _, _, _⟩
  have hpair := congrArg (fun z : Fin n → ℝ ↦ dotProduct z d) (hstationary hzero)
  rw [add_dotProduct, add_dotProduct] at hpair
  rw [← dotProduct_mulVec_eq_transpose_mulVec (A := P.Aeq) (A.eqMultiplier k) d,
    ← dotProduct_mulVec_eq_transpose_mulVec (A := P.Aineq) (A.ineqMultiplier k) d] at hpair
  have hEqZero :
      dotProduct (A.eqMultiplier k) (P.Aeq.mulVec d) = 0 := by
    -- The release direction still satisfies every equality constraint derivative.
    simp [hd.1]
  have hIneq :
      dotProduct (A.ineqMultiplier k) (P.Aineq.mulVec d) =
        A.ineqMultiplier k (A.leavingIndex k) := by
    -- Every retained or inactive inequality contributes zero, so only the leaving multiplier
    -- survives.
    rw [dotProduct, Finset.sum_eq_single (A.leavingIndex k)]
    · simp [hleaving]
    · intro i _ hiNe
      by_cases hiWorking : i ∈ A.workingSet k
      · have hiNext : i ∈ A.workingSet (k + 1) := by
          rw [hdrop.workingSet_eq]
          exact Finset.mem_erase.2 ⟨hiNe, hiWorking⟩
        have hiZero : (P.Aineq.mulVec d) i = 0 := hd.2 i hiNext
        rw [hiZero]
        simp
      · rw [hinactive hzero i hiWorking]
        simp
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hlinear :
      dotProduct (P.G.mulVec (A.x k)) d + dotProduct P.g d =
        A.ineqMultiplier k (A.leavingIndex k) := by
    rw [hEqZero, hIneq] at hpair
    simpa using hpair
  simpa [hdrop.iterate_eq] using hlinear

/-- Helper for Chapter09 Theorem 9.4.4: after a zero-direction drop, the reduced working-set
subproblem already admits a feasible direction with strictly negative subproblem value. -/
theorem existsNegativeWorkingSetSubproblemDirection_of_zeroDirectionDrop
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    {k : ℕ} (hk : A.active k)
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k))
    (hzero : A.direction k = 0)
    (hdrop :
      ZeroDirectionDropState
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.x k)
        (A.x (k + 1))
        (A.ineqMultiplier k)
        (A.leavingIndex k))
    (hlink :
      LinearIndepOn ℝ
        (fun i : Fin (me + mi) ↦
          gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
        (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k)))) :
    ∃ d : Point,
      d ∈ P.workingSetFeasibleDirections (A.workingSet (k + 1)) ∧
      P.workingSetSubproblemObjective (A.x (k + 1)) d < 0 := by
  obtain ⟨d, hd, hleaving⟩ :=
    releaseDirection_of_zeroDirectionDrop P A hk hdrop hlink
  have hlinear :
      dotProduct (P.G.mulVec (A.x (k + 1))) d + dotProduct P.g d < 0 := by
    -- The release direction exposes the negative leaving multiplier as the linear coefficient.
    rw [releaseDirection_linearPart_eq_leavingMultiplier P A hstage hzero hdrop hd hleaving]
    exact hdrop.multiplier_neg
  have hquadratic : 0 ≤ dotProduct d (P.G.mulVec d) := by
    -- Positive semidefiniteness gives the nonnegative quadratic coefficient.
    simpa using hG.dotProduct_mulVec_nonneg d
  obtain ⟨ε, hεpos, hnegε⟩ :=
    existsPosSmul_makesLinearQuadratic_negative hlinear hquadratic
  refine ⟨ε • d, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · -- Scaling preserves the reduced working-set feasible-direction equations.
      simp [Matrix.mulVec_smul, hd.1]
    · intro i hi
      simp [Matrix.mulVec_smul, hd.2 i hi]
  · -- Rewrite the reduced subproblem value of the scaled release direction into the scalar
    -- quadratic polynomial from the previous lemma.
    calc
      P.workingSetSubproblemObjective (A.x (k + 1)) (ε • d)
          = ε * (dotProduct (P.G.mulVec (A.x (k + 1))) d + dotProduct P.g d) +
              ((ε ^ 2) / 2 : ℝ) * dotProduct d (P.G.mulVec d) := by
                rw [QuadraticProgram.workingSetSubproblemObjective]
                simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, mul_add, pow_two,
                  mul_assoc, mul_comm]
                ring
      _ < 0 := hnegε

/-- Helper for Chapter09 Theorem 9.4.4: in the bounded-branch contradiction context, the
quadratic objective is nonincreasing along all later active stages. -/
theorem objective_nonincreasing_along_activeStages
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    (hactiveAll : ∀ k : ℕ, A.active k)
    (hNoUnbounded :
      ∀ k : ℕ, A.active k →
        ¬ ActiveSetMethod.UnboundedStage P (A.x k) (A.workingSet k))
    (hNoTerminated : ¬ ∃ k : ℕ, A.terminatedAt k) :
    ∀ ⦃k j : ℕ⦄, k ≤ j → P.objective (A.x j) ≤ P.objective (A.x k)
  | k, 0, hkj => by
      -- The base case can only occur when both indices are `0`.
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
      subst hk0
      exact le_rfl
  | k, j + 1, hkj => by
      by_cases hEq : k = j + 1
      · -- When the indices coincide, the objective comparison is trivial.
        subst hEq
        exact le_rfl
      · -- Otherwise apply one-step monotonicity at stage `j` and iterate the induction.
        have hkj' : k ≤ j := by omega
        have hjActive : A.active j := hactiveAll j
        have hstage :
            ActiveSetMethod.SolvedStage
              P
              (A.x j)
              (A.workingSet j)
              (A.workingSet (j + 1))
              (A.direction j)
              (A.x (j + 1))
              (A.stepSize j)
              (A.eqMultiplier j)
              (A.ineqMultiplier j)
              (A.enteringIndex j)
              (A.leavingIndex j) := by
          rcases A.stage j hjActive with hstage | hunbounded
          · exact hstage
          · exact False.elim (hNoUnbounded j hjActive hunbounded)
        have hnotTerm : ¬ A.terminatedAt j := by
          intro hterm
          exact hNoTerminated ⟨j, hterm⟩
        have hstep :
            P.objective (A.x (j + 1)) ≤ P.objective (A.x j) :=
          objective_nonincreasing_of_activeSolvedStage P A hG hjActive hstage hnotTerm
        exact le_trans hstep (objective_nonincreasing_along_activeStages P A hG hactiveAll
          hNoUnbounded hNoTerminated hkj')

/-- Helper for Chapter09 Theorem 9.4.4: once a zero-direction Step-2 drop is followed by a
strict objective decrease at stage `k + 2`, the old working set from stage `k` never reappears
at any later active stage. -/
theorem droppedWorkingSet_not_futureWorkingSet_of_strictDrop
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    (hactiveAll : ∀ k : ℕ, A.active k)
    (hNoUnbounded :
      ∀ k : ℕ, A.active k →
        ¬ ActiveSetMethod.UnboundedStage P (A.x k) (A.workingSet k))
    (hNoTerminated : ¬ ∃ k : ℕ, A.terminatedAt k)
    {k : ℕ} (hk : A.active k)
    (hzero : A.direction k = 0)
    (hnotTerm : ¬ A.terminatedAt k)
    (hstrict : P.objective (A.x (k + 2)) < P.objective (A.x k)) :
    ∀ ⦃j : ℕ⦄, k < j → A.active j → A.workingSet j ≠ A.workingSet k := by
  rcases A.stage k hk with hstage | hunbounded
  · have hstageSolved :
        ActiveSetMethod.SolvedStage
          P
          (A.x k)
          (A.workingSet k)
          (A.workingSet (k + 1))
          (A.direction k)
          (A.x (k + 1))
          (A.stepSize k)
          (A.eqMultiplier k)
          (A.ineqMultiplier k)
          (A.enteringIndex k)
          (A.leavingIndex k) := hstage
    rcases hstage with
      ⟨_, _, _, _, hzeroBranch, _, _, _, _⟩
    rcases hzeroBranch hzero with hterm | hdrop
    · exact False.elim (hnotTerm ⟨hk, hzero, hterm⟩)
    · intro j hkj hjActive hws
      by_cases hnext : j = k + 1
      · -- The immediate successor stage has the erased working set, so it cannot equal the old
        -- one.
        subst hnext
        rw [hdrop.workingSet_eq] at hws
        exact (Finset.erase_ne_self.mpr hdrop.leaving_mem) hws
      · -- Any later return would contradict the strict drop at `k + 2` together with the zero-
        -- direction minimum property on the old working set.
        have hk2j : k + 2 ≤ j := by omega
        have hfutureObj :
            P.objective (A.x j) ≤ P.objective (A.x (k + 2)) :=
          objective_nonincreasing_along_activeStages P A hG hactiveAll hNoUnbounded
            hNoTerminated hk2j
        have holdObj :
            P.objective (A.x k) ≤ P.objective (A.x j) :=
          objective_le_of_zeroDirection_sameWorkingSet P A hk hjActive hstageSolved hzero hws
        linarith
  · exact False.elim (hNoUnbounded k hk hunbounded)

/-- Helper for Chapter09 Theorem 9.4.4: if every nonterminal zero-direction active stage drops a
working inequality whose old working set can never return, then the finite collection of working
sets contradicts the existence of such a stage in every future window. -/
theorem false_of_dropWindow_of_noReturn
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hdropWindow :
      ∀ s : ℕ,
        ∃ j : ℕ,
          s ≤ j ∧
            j ≤ s + n + 1 ∧
            A.active j ∧
            A.direction j = 0 ∧
            ¬ A.terminatedAt j)
    (hnoReturn :
      ∀ ⦃k j : ℕ⦄,
        A.active k →
        A.direction k = 0 →
        ¬ A.terminatedAt k →
        k < j →
        A.active j →
        A.workingSet j ≠ A.workingSet k) :
    False := by
  classical
  let stages : ℕ → ℕ :=
    Nat.rec
      (Classical.choose (hdropWindow 0))
      (fun _ previous ↦ Classical.choose (hdropWindow (previous + 1)))
  have hstageBase :
      A.active (stages 0) ∧ A.direction (stages 0) = 0 ∧ ¬ A.terminatedAt (stages 0) := by
    -- The first chosen stage comes from the window that starts at `0`.
    rcases Classical.choose_spec (hdropWindow 0) with
      ⟨_, _, hactive, hzero, hnotTerm⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [stages] using hactive
    · simpa [stages] using hzero
    · simpa [stages] using hnotTerm
  have hstageSucc :
      ∀ r : ℕ,
        stages r + 1 ≤ stages (r + 1) ∧
          A.active (stages (r + 1)) ∧
          A.direction (stages (r + 1)) = 0 ∧
          ¬ A.terminatedAt (stages (r + 1)) := by
    intro r
    -- Each later chosen stage starts strictly after the previous one.
    rcases Classical.choose_spec (hdropWindow (stages r + 1)) with
      ⟨hstart, _, hactive, hzero, hnotTerm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [stages] using hstart
    · simpa [stages] using hactive
    · simpa [stages] using hzero
    · simpa [stages] using hnotTerm
  have hstages_active : ∀ r : ℕ, A.active (stages r)
    | 0 => hstageBase.1
    | r + 1 => (hstageSucc r).2.1
  have hstages_zero : ∀ r : ℕ, A.direction (stages r) = 0
    | 0 => hstageBase.2.1
    | r + 1 => (hstageSucc r).2.2.1
  have hstages_notTerm : ∀ r : ℕ, ¬ A.terminatedAt (stages r)
    | 0 => hstageBase.2.2
    | r + 1 => (hstageSucc r).2.2.2
  have hstages_step : ∀ r : ℕ, stages r < stages (r + 1) := by
    intro r
    exact lt_of_lt_of_le (Nat.lt_succ_self (stages r)) (hstageSucc r).1
  have hstages_strictMono : StrictMono stages :=
    strictMono_nat_of_lt_succ hstages_step
  let workingSets : Fin (Fintype.card (Finset (Fin mi)) + 1) → Finset (Fin mi) :=
    fun r ↦ A.workingSet (stages r)
  obtain ⟨i, j, hij, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt workingSets (by simp)
  rcases lt_or_gt_of_ne hij with hijLt | hjiLt
  · have hwsNe :
        A.workingSet (stages j) ≠ A.workingSet (stages i) :=
      hnoReturn (hstages_active i) (hstages_zero i) (hstages_notTerm i)
        (hstages_strictMono hijLt) (hstages_active j)
    exact hwsNe (by simpa [workingSets] using hEq.symm)
  · have hwsNe :
        A.workingSet (stages i) ≠ A.workingSet (stages j) :=
      hnoReturn (hstages_active j) (hstages_zero j) (hstages_notTerm j)
        (hstages_strictMono hjiLt) (hstages_active i)
    exact hwsNe (by simpa [workingSets] using hEq)

/-- Helper for Chapter09 Theorem 9.4.4: in the bounded-below branch, the active-set run must
eventually satisfy the Step-2 stopping test. -/
private theorem existsTerminatedStage_of_bddBelow
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k))))
    (hBdd : BddBelow (P.objective '' P.feasibleSet)) :
    ∃ k : ℕ, A.terminatedAt k := by
  classical
  -- Route correction: the bounded case now factors through the fixed-working-set comparison
  -- lemma above and the new monotonicity helper; the remaining missing piece is the source
  -- Step-2 progress mechanism after a zero-direction drop.
  by_contra hNoTerminated
  have hNoUnbounded :
      ∀ k : ℕ, A.active k →
        ¬ ActiveSetMethod.UnboundedStage P (A.x k) (A.workingSet k) := by
    intro k hk hunbounded
    exact unboundedBelow_of_unboundedStage P A hk hunbounded hBdd
  have hactiveAll : ∀ k : ℕ, A.active k := by
    intro k
    induction k with
    | zero =>
        exact A.active_zero
    | succ k ih =>
        refine (A.active_succ_iff k).2 ?_
        refine ⟨ih, ?_, hNoUnbounded k ih⟩
        intro hterm
        exact hNoTerminated ⟨k, ⟨ih, hterm.1, hterm.2⟩⟩
  have hzeroWindow :
      ∀ s : ℕ, ∃ j : ℕ, s ≤ j ∧ j ≤ s + n + 1 ∧ A.active j ∧ A.direction j = 0 := by
    intro s
    exact
      existsZeroDirectionStage_le_add_of_noUnbounded
        P A hlin (hactiveAll s) (fun {_} hs hj => hNoUnbounded _ hj)
  have hdropWindow :
      ∀ s : ℕ,
        ∃ j : ℕ,
          s ≤ j ∧
            j ≤ s + n + 1 ∧
            A.active j ∧
            A.direction j = 0 ∧
            ¬ A.terminatedAt j := by
    intro s
    rcases hzeroWindow s with ⟨j, hsj, hjs, hjActive, hjZero⟩
    refine ⟨j, hsj, hjs, hjActive, hjZero, ?_⟩
    intro hterm
    exact hNoTerminated ⟨j, hterm⟩
  have hstrictDrop :
      ∀ ⦃k : ℕ⦄,
        A.active k →
        A.direction k = 0 →
        ¬ A.terminatedAt k →
        P.objective (A.x (k + 2)) < P.objective (A.x k) := by
    intro k hk hzero hnotTerm
    rcases A.stage k hk with hstage | hunbounded
    · have hstageSolved := hstage
      rcases hstage with
        ⟨_, _, _, _, hzeroBranch, _, _, _, _⟩
      rcases hzeroBranch hzero with hterm | hdrop
      · exact False.elim (hnotTerm ⟨hk, hzero, hterm⟩)
      · have hkNext : A.active (k + 1) := hactiveAll (k + 1)
        rcases A.stage (k + 1) hkNext with hstageNext | hunboundedNext
        · obtain ⟨d, hd, hnegativeCandidate⟩ :=
            existsNegativeWorkingSetSubproblemDirection_of_zeroDirectionDrop
              P
              A
              hG
              hk
              hstageSolved
              hzero
              hdrop
              (hlin k hk)
          have hnegativeNext :
              P.workingSetSubproblemObjective (A.x (k + 1)) (A.direction (k + 1)) < 0 := by
            -- Compare the solved stage at `k + 1` against the negative reduced candidate.
            have hsolveNext :
                P.solvesWorkingSetSubproblem
                  (A.x (k + 1))
                  (A.workingSet (k + 1))
                  (A.direction (k + 1)) := hstageNext.2.1
            have hmin :=
              (isMinOn_iff.mp <|
                (P.solvesWorkingSetSubproblem_iff
                  (A.x (k + 1))
                  (A.workingSet (k + 1))
                  (A.direction (k + 1))).1 hsolveNext) d hd
            exact lt_of_le_of_lt hmin hnegativeCandidate
          have hstrictNext :
              P.objective (A.x (k + 2)) < P.objective (A.x (k + 1)) :=
            objective_strictDecrease_of_activeSolvedStage_of_negativeSubproblem
              P A hG hstageNext hnegativeNext
          simpa [hdrop.iterate_eq] using hstrictNext
        · exact False.elim (hNoUnbounded (k + 1) hkNext hunboundedNext)
    · exact False.elim (hNoUnbounded k hk hunbounded)
  have hnoReturn :
      ∀ ⦃k j : ℕ⦄,
        A.active k →
        A.direction k = 0 →
        ¬ A.terminatedAt k →
        k < j →
        A.active j →
        A.workingSet j ≠ A.workingSet k := by
    intro k j hk hzero hnotTerm hkj hj
    exact
      droppedWorkingSet_not_futureWorkingSet_of_strictDrop
        P A hG hactiveAll hNoUnbounded hNoTerminated hk hzero hnotTerm
        (hstrictDrop hk hzero hnotTerm) hkj hj
  exact false_of_dropWindow_of_noReturn P A hdropWindow hnoReturn

/-- Chapter09 Theorem 9.4.4

For the sequence generated by Algorithm 9.4.2 for a convex quadratic program, if at every
genuine algorithm iterate `x_k` the constraint normals `a_i` with `i ∈ E ∪ I(x_k)` are linearly
independent, then either the method terminates in finite iterations at a KKT point of `P`, or
the quadratic program is unbounded below on its feasible set. -/
theorem finiteKKT_or_unboundedBelow_of_activeConstraintLinIndep
    (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k)))) :
    (∃ k : ℕ,
      A.terminatedAt k ∧
        P.toConstrainedOptimizationProblem.IsKKTPoint
          (pointEquiv (A.x k))
          (multiplierVector (A.eqMultiplier k, A.ineqMultiplier k))) ∨
      ¬ BddBelow (P.objective '' P.feasibleSet) := by
  by_cases hBdd : BddBelow (P.objective '' P.feasibleSet)
  · -- Route correction: the theorem now isolates bounded-case termination from the final KKT
    -- transfer, instead of trying to close both branches inside one long proof script.
    left
    obtain ⟨k, hterm⟩ := existsTerminatedStage_of_bddBelow P A hG hlin hBdd
    rcases A.stage k hterm.1 with hstage | hunbounded
    · exact ⟨k, hterm, isKKTPoint_of_terminatedSolvedStage P A hterm hstage⟩
    · exact False.elim <| unboundedBelow_of_unboundedStage P A hterm.1 hunbounded hBdd
  · exact Or.inr hBdd

end QuadraticProgram

end Chapter09Theorem944
