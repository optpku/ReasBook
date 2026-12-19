/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_3
import SunYuanOptimizationTheoryMethods.Chapter13.Remark_13_1_extra_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

noncomputable section

section

variable {n m : ℕ}

local notation "Step" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
local notation "Decision" => EuclideanSpace ℝ (Fin (n + 1))
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Jacobian" => Matrix (Fin n) (Fin m) ℝ

-- Domain-style sampling for this refine pass:
-- * primary domain: trust-region penalty subproblems and their quadratic-program
--   reformulations;
-- * sampled owner declarations:
--   `linftyNorm` and `IsVectorNorm` from Chapter 01, `trustRegionPenaltySubproblem` and
--   `trustRegionPenaltyObjective` from Chapter 13, together with Chapter 9's
--   `QuadraticProgram.objective` and `QuadraticProgram.feasibleSet`;
-- * source-facing owner: `trustRegionPenaltySubproblem`;
-- * core/canonical owner: `QuadraticProgram`;
-- * bridge/view in this file: the quadratic/`ℓ∞`/negative-part specialization and its
--   lifted quadratic-program reformulation.

/-- The quadratic trust-region model
`d ↦ g_kᵀ d + (1 / 2) dᵀ B_k d` on the Chapter 13 step space
`EuclideanSpace ℝ (Fin n)`. -/
def quadraticModelObjective
    (g : Step) (B : MatrixN) (d : Step) : ℝ :=
  dotProduct g d + (1 / 2 : ℝ) * dotProduct d (B.mulVec d)

/-- The decision vector `(d, t)` for the quadratic-program reformulation. -/
def liftDecision
    (d : Step) (t : ℝ) : Decision :=
  WithLp.toLp 2 (Fin.snoc d.ofLp t)

/-- The `d`-component of a reformulation decision vector `(d, t)`. -/
def stepComponent
    (x : Decision) : Step :=
  WithLp.toLp 2 (Fin.init x.ofLp)

/-- The epigraph variable `t` in a reformulation decision vector `(d, t)`. -/
def slackComponent
    (x : Decision) : ℝ :=
  x (Fin.last n)

/-- Projecting the lifted decision `(d, t)` back to the step component recovers `d`. -/
@[simp] theorem stepComponent_liftDecision
    (d : Step) (t : ℝ) :
    stepComponent (liftDecision d t) = d := by
  ext i
  simp [stepComponent, liftDecision]

/-- Projecting the lifted decision `(d, t)` to the slack coordinate recovers `t`. -/
@[simp] theorem slackComponent_liftDecision
    (d : Step) (t : ℝ) :
    slackComponent (liftDecision d t) = t := by
  simp [slackComponent, liftDecision]

/-- The coordinate vector `e_i` in `ℝ^(n+1)`, used to encode the trust-region and `t ≥ 0`
inequalities of the reformulated quadratic program. -/
def decisionCoordinateVector
    (i : Fin (n + 1)) : Decision :=
  EuclideanSpace.single i 1

/-- The `i`-th column of `A_k`, viewed as a step-space vector so that its pairing with `d`
recovers the `i`-th component of `A_kᵀ d`. -/
def constraintColumn
    (A : Jacobian) (i : Fin m) : Step :=
  WithLp.toLp 2 (A.col i)

/-- The symmetric part `(B + Bᵀ) / 2` of the source Hessian block `B`. This is the canonical
quadratic-program owner data because it yields the same quadratic form `dᵀ B d`. -/
def symmetricPart
    (B : MatrixN) : MatrixN :=
  (1 / 2 : ℝ) • (B + B.transpose)

/-- The symmetric part of `B` is symmetric. -/
theorem isSymm_symmetricPart
    (B : MatrixN) :
    (symmetricPart B).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [symmetricPart]
  ring

/-- The lifted Hessian matrix on `(d, t)` uses the symmetric part of the source block `B_k` on
the `d` coordinates and zeros in the last row and last column, so the reformulated objective
stays quadratic in `d` and linear in `t`. -/
def liftedHessianMatrix
    (B : MatrixN) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.snoc
    (fun i : Fin n ↦ Fin.snoc (fun j : Fin n ↦ symmetricPart B i j) 0)
    (fun _ : Fin (n + 1) ↦ 0)

/-- Helper for Chapter13 Exercise 13.1: replacing `B` by `symmetricPart B` does not change the
quadratic form `dᵀ B d`. -/
lemma quadraticForm_symmetricPart_eq
    (B : MatrixN) (d : Step) :
    dotProduct d ((symmetricPart B).mulVec d) = dotProduct d (B.mulVec d) := by
  -- Expand the symmetric part once and then use the transpose bilinear identity.
  rw [symmetricPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add]
  rw [Matrix.dotProduct_transpose_mulVec (A := B) (x := d) (y := d)]
  ring

/-- Helper for Chapter13 Exercise 13.1: pairing a lifted vector `(d, t)` with a decision vector
splits into the step pairing and the slack term. -/
lemma liftDecision_dot_eq
    (d : Step) (t : ℝ) (x : Decision) :
    dotProduct (liftDecision d t) x =
      dotProduct d (stepComponent x) + t * slackComponent x := by
  -- Split the `Fin (n + 1)` dot product into the first `n` coordinates and the last one.
  rw [dotProduct, Fin.sum_univ_castSucc, dotProduct]
  simp [liftDecision, stepComponent, slackComponent, Fin.init_def, add_comm]

/-- Helper for Chapter13 Exercise 13.1: the lifted Hessian acts on the step coordinates by
`symmetricPart B` and annihilates the slack coordinate. -/
lemma liftedHessianMatrix_mulVec_eq
    (B : MatrixN) (x : Decision) :
    (liftedHessianMatrix B).mulVec x =
      liftDecision (Matrix.toEuclideanLin (symmetricPart B) (stepComponent x)) 0 := by
  -- Check separately the step coordinates and the last slack coordinate.
  ext i
  induction i using Fin.lastCases with
  | last =>
      simp [liftedHessianMatrix, liftDecision, stepComponent, Matrix.mulVec]
  | cast i =>
      simp [Matrix.mulVec, dotProduct, liftedHessianMatrix, liftDecision, stepComponent,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.init_def, Fin.sum_univ_castSucc]

/-- The inequalities in the quadratic-program reformulation: one family for
`t ≥ -(c_k + A_kᵀ d)`, one for `t ≥ 0`, and two families for `-Δ_k ≤ d_j ≤ Δ_k`. -/
inductive ReformulationConstraintIndex (n m : ℕ)
  | penalty (i : Fin m)
  | slackNonneg
  | trustRegionLower (j : Fin n)
  | trustRegionUpper (j : Fin n)
deriving Fintype, DecidableEq

/-- The coefficient vector of each linear inequality in the reformulated quadratic program. -/
def reformulationConstraintVector
    (A : Jacobian) :
    ReformulationConstraintIndex n m → Decision
  | .penalty i => liftDecision (constraintColumn A i) 1
  | .slackNonneg => decisionCoordinateVector (Fin.last n)
  | .trustRegionLower j => decisionCoordinateVector j.castSucc
  | .trustRegionUpper j => -decisionCoordinateVector j.castSucc

/-- The right-hand side of each linear inequality in the reformulated quadratic program. -/
def reformulationConstraintRhs
    (c : ConstraintPoint) (Δ : ℝ) :
    ReformulationConstraintIndex n m → ℝ
  | .penalty i => -c i
  | .slackNonneg => 0
  | .trustRegionLower _ => -Δ
  | .trustRegionUpper _ => -Δ

/-- Helper for Chapter13 Exercise 13.1: pairing the `i`-th constraint column with a step
recovers the `i`-th coordinate of `Aᵀ d`. -/
lemma constraintColumn_dot_eq_transpose_apply
    (A : Jacobian) (i : Fin m) (d : Step) :
    dotProduct (constraintColumn A i) d = (Matrix.toEuclideanLin A.transpose d) i := by
  -- Both sides expand to the same coordinate sum `∑ j, A j i * d j`.
  simp [constraintColumn, dotProduct, Matrix.col_apply, Matrix.mulVec, Matrix.transpose,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Helper for Chapter13 Exercise 13.1: for the `ℓ∞` trust region, feasibility is equivalent to
the coordinatewise box bounds `-Δ ≤ d_j ≤ Δ`. -/
lemma mem_trustRegionPenaltyFeasibleSet_linfty_iff_coordwise
    [Nonempty (Fin n)]
    (Δ : ℝ) (d : Step) :
    d ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ↔
      ∀ j : Fin n, -Δ ≤ d j ∧ d j ≤ Δ := by
  -- Rewrite the `ℓ∞` bound as a finite coordinate supremum and compare each coordinate
  -- separately.
  rw [mem_trustRegionPenaltyFeasibleSet_iff, satisfiesTrustRegionConstraint_iff,
    linftyNorm_eq_finset_sup'_abs]
  constructor
  · intro h j
    have hj : j ∈ Finset.univ := by
      simp
    exact abs_le.mp
      ((Finset.le_sup' (s := Finset.univ) (f := fun i : Fin n ↦ |d i|) hj).trans h)
  · intro h
    refine Finset.sup'_le (s := Finset.univ) (f := fun i : Fin n ↦ |d i|) Finset.univ_nonempty ?_
    intro j hj
    exact abs_le.mpr (h j)

/-- Helper for Chapter13 Exercise 13.1: if `t` dominates every quantity `-y i`, then it also
dominates the `ℓ∞` norm of the negative-part vector `y⁻`. -/
lemma linftyNorm_negPart_le_of_forall_neg_le
    [Nonempty (Fin m)]
    (y : ConstraintPoint) (t : ℝ)
    (ht : 0 ≤ t) (hy : ∀ i : Fin m, -y i ≤ t) :
    ‖(y⁻).ofLp‖∞ ≤ t := by
  -- Bound each coordinate of `y⁻` by `t`, then take the finite coordinate supremum.
  rw [linftyNorm_eq_finset_sup'_abs]
  refine
    Finset.sup'_le (s := Finset.univ) (f := fun i : Fin m ↦ |(y⁻) i|) Finset.univ_nonempty ?_
  intro i hi
  have hcoord_le : (y i)⁻ ≤ t := by
    by_cases hyi : y i ≤ 0
    · rw [negPart_eq_neg.mpr hyi]
      exact hy i
    · have hyi_nonneg : 0 ≤ y i := (lt_of_not_ge hyi).le
      rw [negPart_eq_zero.mpr hyi_nonneg]
      exact ht
  have hcoord_nonneg : 0 ≤ (y i)⁻ := by
    simpa using (negPart_nonneg (y i))
  have habs : |(y i)⁻| ≤ t := by
    simpa [abs_of_nonneg hcoord_nonneg] using hcoord_le
  simpa [constraintPoint_negPart_apply] using habs

/-- Helper for Chapter13 Exercise 13.1: evaluating a reformulation row on a decision vector gives
the expected scalar inequality expression. -/
lemma reformulationConstraintVector_dot_eq
    (A : Jacobian) (x : Decision) :
    ∀ idx : ReformulationConstraintIndex n m,
      dotProduct (reformulationConstraintVector A idx) x =
        match idx with
        | .penalty i => dotProduct (constraintColumn A i) (stepComponent x) + slackComponent x
        | .slackNonneg => slackComponent x
        | .trustRegionLower j => stepComponent x j
        | .trustRegionUpper j => -stepComponent x j
  | .penalty i => by
      simp [reformulationConstraintVector, liftDecision_dot_eq]
  | .slackNonneg => by
      simp [reformulationConstraintVector, decisionCoordinateVector, slackComponent]
  | .trustRegionLower j => by
      simp [reformulationConstraintVector, decisionCoordinateVector, stepComponent, Fin.init_def]
  | .trustRegionUpper j => by
      simp [reformulationConstraintVector, decisionCoordinateVector, stepComponent, Fin.init_def]

/-- Chapter13 Exercise 13.1: the quadratic/`ℓ∞`/negative-part specialization of the Chapter 13
penalty subproblem is reformulated as the explicit quadratic program on the lifted variable
`(d, t) ∈ ℝ^(n+1)`. This declaration is the bridge/view layer from the Chapter 13
trust-region-penalty source data to Chapter 9's canonical owner `QuadraticProgram`. -/
def reformulatedQuadraticProgram
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) :
    QuadraticProgram (n + 1) 0 (Fintype.card (ReformulationConstraintIndex n m)) :=
  let e : ReformulationConstraintIndex n m ≃
      Fin (Fintype.card (ReformulationConstraintIndex n m)) :=
    Fintype.equivFin (ReformulationConstraintIndex n m)
  { G := liftedHessianMatrix B
    hG_symm := by
      rw [Matrix.IsSymm.ext_iff]
      intro i j
      have hSymm := isSymm_symmetricPart B
      induction i using Fin.lastCases with
      | last =>
          induction j using Fin.lastCases <;>
            simp [liftedHessianMatrix, Fin.snoc_last, Fin.snoc_castSucc]
      | cast i =>
          induction j using Fin.lastCases with
          | last =>
              simp [liftedHessianMatrix, Fin.snoc_last, Fin.snoc_castSucc]
          | cast j =>
              simpa [liftedHessianMatrix, Fin.snoc_castSucc] using Matrix.IsSymm.apply hSymm i j
    g := liftDecision g σ
    Aeq := 0
    beq := 0
    Aineq := fun i j ↦ reformulationConstraintVector A (e.symm i) j
    bineq := WithLp.toLp 2 fun i ↦ reformulationConstraintRhs c Δ (e.symm i) }

/-- The Chapter 9 quadratic-program objective of the lifted reformulation is exactly
`g_kᵀ d + (1 / 2) dᵀ B_k d + σ_k t` on the decision variable `(d, t)`. -/
theorem reformulatedQuadraticProgram_objective_eq
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) (x : Decision) :
    (reformulatedQuadraticProgram g B σ c A Δ).objective x =
      quadraticModelObjective g B (stepComponent x) + σ * slackComponent x := by
  -- Replace the symmetric block by the original quadratic form on the step coordinates.
  have hstep :
      dotProduct (Matrix.toEuclideanLin (symmetricPart B) (stepComponent x)) (stepComponent x) =
        dotProduct (stepComponent x) ((symmetricPart B).mulVec (stepComponent x)) := by
    rw [dotProduct_comm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hquad :
      dotProduct x (liftDecision (Matrix.toEuclideanLin (symmetricPart B) (stepComponent x)) 0) =
        dotProduct (stepComponent x) ((symmetricPart B).mulVec (stepComponent x)) := by
    rw [dotProduct_comm, liftDecision_dot_eq, zero_mul, add_zero, hstep]
  calc
    (reformulatedQuadraticProgram g B σ c A Δ).objective x
        = (1 / 2 : ℝ) *
            dotProduct x
              (liftDecision (Matrix.toEuclideanLin (symmetricPart B) (stepComponent x)) 0) +
          dotProduct (liftDecision g σ) x := by
            simp [reformulatedQuadraticProgram, QuadraticProgram.objective_eq,
              liftedHessianMatrix_mulVec_eq]
    _ = (1 / 2 : ℝ) *
            dotProduct (stepComponent x) ((symmetricPart B).mulVec (stepComponent x)) +
          (dotProduct g (stepComponent x) + σ * slackComponent x) := by
            rw [hquad, liftDecision_dot_eq]
    _ = quadraticModelObjective g B (stepComponent x) + σ * slackComponent x := by
          rw [quadraticModelObjective, quadraticForm_symmetricPart_eq]
          ring

/-- Membership in the feasible set of the lifted quadratic program is exactly the conjunction of
the `ℓ∞` trust-region bound, the nonnegativity constraint `t ≥ 0`, and the epigraph
inequalities `-(c_k + A_kᵀ d)_i ≤ t`. -/
@[simp] theorem mem_reformulatedQuadraticProgram_feasibleSet_iff
    [Nonempty (Fin n)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) (x : Decision) :
    x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ↔
      stepComponent x ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧
        0 ≤ slackComponent x ∧
          ∀ i : Fin m, -(linearizedConstraintValue c A (stepComponent x) i) ≤ slackComponent x := by
  let e : ReformulationConstraintIndex n m ≃
      Fin (Fintype.card (ReformulationConstraintIndex n m)) :=
    Fintype.equivFin (ReformulationConstraintIndex n m)
  rw [QuadraticProgram.mem_feasibleSet_iff]
  constructor
  · rintro ⟨_, hineq⟩
    have hrows :
        ∀ idx : ReformulationConstraintIndex n m,
          reformulationConstraintRhs c Δ idx ≤
            dotProduct (reformulationConstraintVector A idx) x := by
      intro idx
      simpa [reformulatedQuadraticProgram, e, Matrix.mulVec, dotProduct] using hineq (e idx)
    refine ⟨?_, ?_, ?_⟩
    · -- Read off the lower and upper box constraints from the two trust-region rows.
      rw [mem_trustRegionPenaltyFeasibleSet_linfty_iff_coordwise]
      intro j
      constructor
      · have hlower := hrows (.trustRegionLower j)
        simpa [reformulationConstraintVector_dot_eq, reformulationConstraintRhs] using hlower
      · have hupper := hrows (.trustRegionUpper j)
        have hupper' : -Δ ≤ -stepComponent x j := by
          simpa [reformulationConstraintVector_dot_eq, reformulationConstraintRhs] using hupper
        linarith
    · -- The slack row is exactly the nonnegativity condition on `t`.
      have hslack := hrows .slackNonneg
      simpa [reformulationConstraintVector_dot_eq, reformulationConstraintRhs] using hslack
    · intro i
      -- The penalty row is the epigraph inequality `-(c + Aᵀ d)_i ≤ t`.
      have hpenalty := hrows (.penalty i)
      have hpenalty' :
          -c i ≤ dotProduct (constraintColumn A i) (stepComponent x) + slackComponent x := by
        simpa [reformulationConstraintVector_dot_eq, reformulationConstraintRhs] using hpenalty
      rw [linearizedConstraintValue_apply]
      rw [constraintColumn_dot_eq_transpose_apply] at hpenalty'
      linarith
  · rintro ⟨htrust, ht, hpenalty⟩
    refine ⟨by simp [reformulatedQuadraticProgram], ?_⟩
    have hbox :
        ∀ j : Fin n, -Δ ≤ stepComponent x j ∧ stepComponent x j ≤ Δ :=
      (mem_trustRegionPenaltyFeasibleSet_linfty_iff_coordwise Δ (stepComponent x)).1 htrust
    intro j
    cases hidx : e.symm j with
    | penalty i =>
        have hpenalty_i := hpenalty i
        have hrow :
            -c i ≤ dotProduct (constraintColumn A i) (stepComponent x) + slackComponent x := by
          rw [linearizedConstraintValue_apply] at hpenalty_i
          rw [constraintColumn_dot_eq_transpose_apply]
          linarith
        have hvalue :
            reformulationConstraintRhs c Δ
                (ReformulationConstraintIndex.penalty (n := n) (m := m) i) ≤
              dotProduct
                (reformulationConstraintVector A
                  (ReformulationConstraintIndex.penalty (n := n) (m := m) i)) x := by
          simpa [reformulationConstraintRhs, reformulationConstraintVector_dot_eq] using hrow
        simpa [reformulatedQuadraticProgram, e, hidx, Matrix.mulVec, dotProduct] using hvalue
    | slackNonneg =>
        have hvalue :
            reformulationConstraintRhs c Δ
                (ReformulationConstraintIndex.slackNonneg (n := n) (m := m)) ≤
              dotProduct
                (reformulationConstraintVector A
                  (ReformulationConstraintIndex.slackNonneg (n := n) (m := m))) x := by
          simpa [reformulationConstraintRhs, reformulationConstraintVector_dot_eq] using ht
        simpa [reformulatedQuadraticProgram, e, hidx, Matrix.mulVec, dotProduct] using hvalue
    | trustRegionLower j0 =>
        have hj0 := (hbox j0).1
        have hvalue :
            reformulationConstraintRhs c Δ
                (ReformulationConstraintIndex.trustRegionLower (n := n) (m := m) j0) ≤
              dotProduct
                (reformulationConstraintVector A
                  (ReformulationConstraintIndex.trustRegionLower (n := n) (m := m) j0)) x := by
          simpa [reformulationConstraintRhs, reformulationConstraintVector_dot_eq] using hj0
        simpa [reformulatedQuadraticProgram, e, hidx, Matrix.mulVec, dotProduct] using hvalue
    | trustRegionUpper j0 =>
        have hj0 := (hbox j0).2
        have hj0' : -Δ ≤ -stepComponent x j0 := by
          linarith
        have hvalue :
            reformulationConstraintRhs c Δ
                (ReformulationConstraintIndex.trustRegionUpper (n := n) (m := m) j0) ≤
              dotProduct
                (reformulationConstraintVector A
                  (ReformulationConstraintIndex.trustRegionUpper (n := n) (m := m) j0)) x := by
          simpa [reformulationConstraintRhs, reformulationConstraintVector_dot_eq] using hj0'
        simpa [reformulatedQuadraticProgram, e, hidx, Matrix.mulVec, dotProduct] using hvalue

/-- The feasible set of the lifted quadratic program is exactly the explicit epigraph/trust-region
set cut out by the source inequalities. -/
theorem reformulatedQuadraticProgram_feasibleSet_eq
    [Nonempty (Fin n)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) :
    (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet =
      {x | stepComponent x ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧
          0 ≤ slackComponent x ∧
            ∀ i : Fin m, -(linearizedConstraintValue c A (stepComponent x) i) ≤
              slackComponent x} := by
  ext x
  exact mem_reformulatedQuadraticProgram_feasibleSet_iff g B σ c A Δ x

/-- Evaluating the lifted quadratic-program objective at `(d, t)` gives
`g_kᵀ d + (1 / 2) dᵀ B_k d + σ_k t`. -/
@[simp] theorem reformulatedQuadraticProgram_objective_liftDecision_eq
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    (d : Step) (t : ℝ) :
    (reformulatedQuadraticProgram g B σ c A Δ).objective (liftDecision d t) =
      quadraticModelObjective g B d + σ * t := by
  simp [reformulatedQuadraticProgram_objective_eq]

/- Feasibility of `(d, t)` in the lifted reformulation is exactly the conjunction of the
`ℓ∞` trust-region bound, the nonnegativity constraint `t ≥ 0`, and the epigraph inequalities
`-(c_k + A_kᵀ d)_i ≤ t`. -/
@[simp] theorem liftDecision_mem_reformulatedQuadraticProgram_feasibleSet_iff
    [Nonempty (Fin n)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    (d : Step) (t : ℝ) :
    liftDecision d t ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ↔
      d ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧ 0 ≤ t ∧
        ∀ i : Fin m, -(linearizedConstraintValue c A d i) ≤ t := by
  rw [mem_reformulatedQuadraticProgram_feasibleSet_iff]
  simp

/-- If `d` is feasible for the specialized Chapter 13 penalty subproblem, then the exact
epigraph lift `(d, ‖(c_k + A_kᵀ d)⁽-⁾‖∞)` is feasible for the reformulated quadratic program,
and the quadratic-program objective at that lift is exactly the value of the canonical Chapter 13
source-facing owner `trustRegionPenaltySubproblem` at `d`. -/
theorem exactEpigraphLift_mem_reformulatedQuadraticProgram_and_subproblem_eq
    [Nonempty (Fin n)] [Nonempty (Fin m)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    {d : Step} (hd : d ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ) :
    let x := liftDecision d ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞
    x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ∧
      (reformulatedQuadraticProgram g B σ c A Δ).objective x =
        trustRegionPenaltySubproblem
          linftyNorm
          Δ
          (fun y ↦ ‖(y⁻).ofLp‖∞)
          σ
          (quadraticModelObjective g B)
          c
          A
          ⟨d, hd⟩ := by
  change
    liftDecision d ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞ ∈
        (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ∧
      (reformulatedQuadraticProgram g B σ c A Δ).objective
          (liftDecision d ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞) =
        trustRegionPenaltySubproblem
          linftyNorm
          Δ
          (fun y ↦ ‖(y⁻).ofLp‖∞)
          σ
          (quadraticModelObjective g B)
          c
          A
          ⟨d, hd⟩
  refine ⟨?_, ?_⟩
  · -- The exact epigraph height is nonnegative and dominates every negative component.
    rw [liftDecision_mem_reformulatedQuadraticProgram_feasibleSet_iff]
    refine ⟨hd, ?_, ?_⟩
    · obtain ⟨i0⟩ := ‹Nonempty (Fin m)›
      have hi : i0 ∈ Finset.univ := by
        simp
      rw [linftyNorm_eq_finset_sup'_abs]
      exact le_trans (abs_nonneg (((linearizedConstraintValue c A d)⁻) i0))
        (Finset.le_sup' (s := Finset.univ) (f := fun i : Fin m ↦
          |((linearizedConstraintValue c A d)⁻) i|) hi)
    · intro i
      have hcoord_le_norm :
          ((linearizedConstraintValue c A d)⁻) i ≤
            ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞ := by
        have hsup :
            |((linearizedConstraintValue c A d)⁻) i| ≤
              ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞ := by
          rw [linftyNorm_eq_finset_sup'_abs]
          exact
            Finset.le_sup' (s := Finset.univ)
              (f := fun j : Fin m ↦ |((linearizedConstraintValue c A d)⁻) j|) (by simp)
        have hnonneg :
            0 ≤ ((linearizedConstraintValue c A d)⁻) i := by
          simpa [linearizedConstraintValue_negPart_apply] using
            (negPart_nonneg (linearizedConstraintValue c A d i))
        have hnonneg' : 0 ≤ (linearizedConstraintValue c A d i)⁻ := by
          simpa using (negPart_nonneg (linearizedConstraintValue c A d i))
        have habs :
            |(linearizedConstraintValue c A d i)⁻| ≤
              ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞ := by
          simpa [linearizedConstraintValue_negPart_apply] using hsup
        rw [abs_of_nonneg hnonneg'] at habs
        exact habs
      have hneg_le_negPart :
          -(linearizedConstraintValue c A d i) ≤ ((linearizedConstraintValue c A d)⁻) i := by
        by_cases hyi : linearizedConstraintValue c A d i ≤ 0
        · rw [linearizedConstraintValue_negPart_apply, negPart_eq_neg.mpr hyi]
        · have hyi_nonneg : 0 ≤ linearizedConstraintValue c A d i := (lt_of_not_ge hyi).le
          rw [linearizedConstraintValue_negPart_apply, negPart_eq_zero.mpr hyi_nonneg]
          linarith
      exact le_trans hneg_le_negPart hcoord_le_norm
  · -- The lifted objective matches the source penalty objective at the exact epigraph height.
    simp [trustRegionPenaltySubproblem_apply, trustRegionPenaltyObjective_eq]

/-- Every feasible point `(d, t)` of the reformulated quadratic program projects to a
trust-region-feasible step `d`, and its objective dominates the specialized Chapter 13 penalty
objective at that projected step because `t` majorizes `‖(c_k + A_kᵀ d)⁽-⁾‖∞` whenever the
penalty parameter satisfies `σ ≥ 0`. -/
theorem projectedStep_mem_trustRegionPenaltyFeasibleSet_and_objective_le_of_reformulatedFeasible
    [Nonempty (Fin n)] [Nonempty (Fin m)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    (hσ : 0 ≤ σ)
    {x : Decision}
    (hx : x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet) :
    stepComponent x ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧
      trustRegionPenaltyObjective
        (fun y ↦ ‖(y⁻).ofLp‖∞)
        σ
        (quadraticModelObjective g B)
        c
        A
        (stepComponent x) ≤
      (reformulatedQuadraticProgram g B σ c A Δ).objective x := by
  -- Route correction: the objective comparison needs `σ ≥ 0` to preserve the penalty
  -- inequality after multiplying by the slack bound.
  rcases (mem_reformulatedQuadraticProgram_feasibleSet_iff g B σ c A Δ x).1 hx with
    ⟨htrust, ht, hpenalty⟩
  refine ⟨htrust, ?_⟩
  -- The slack variable bounds the negative-part norm of the linearized constraint vector.
  have hnorm :
      ‖((linearizedConstraintValue c A (stepComponent x))⁻).ofLp‖∞ ≤ slackComponent x :=
    linftyNorm_negPart_le_of_forall_neg_le
      (y := linearizedConstraintValue c A (stepComponent x))
      (t := slackComponent x) ht hpenalty
  have hmul :
      σ * ‖((linearizedConstraintValue c A (stepComponent x))⁻).ofLp‖∞ ≤
        σ * slackComponent x :=
    mul_le_mul_of_nonneg_left hnorm hσ
  rw [trustRegionPenaltyObjective_eq, reformulatedQuadraticProgram_objective_eq]
  linarith

#print axioms reformulatedQuadraticProgram

end
