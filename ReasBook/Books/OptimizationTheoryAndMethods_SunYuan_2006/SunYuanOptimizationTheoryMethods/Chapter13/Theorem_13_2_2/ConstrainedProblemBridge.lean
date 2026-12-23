/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_2_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed

noncomputable section

section

variable {n me mi : ℕ}
abbrev CoordinatePoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace LinearTrustRegionProblem

/-- The combined Chapter 8 constraint family attached to `problem` uses the first `me` indices
for the equality residuals `Aeqᵀ x - beq` and the remaining `mi` indices for the inequality
residuals `Aineqᵀ x - bineq`. -/
def standardConstraint
    (problem : LinearTrustRegionProblem n me mi) (i : Fin (me + mi)) (x : CoordinatePoint n) : ℝ :=
  match finSumFinEquiv.symm i with
  | Sum.inl j =>
      Matrix.mulVec (Matrix.transpose problem.equalityMatrix) x.ofLp j - problem.equalityRhs j
  | Sum.inr j =>
      Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) x.ofLp j -
        problem.inequalityRhs j

/-- On the equality side, `standardConstraint` is the residual `aᵢᵀ x - bᵢ`. -/
theorem standardConstraint_castAdd_eq
    (problem : LinearTrustRegionProblem n me mi) (i : Fin me) (x : CoordinatePoint n) :
    problem.standardConstraint (Fin.castAdd mi i) x =
      Matrix.mulVec (Matrix.transpose problem.equalityMatrix) x.ofLp i - problem.equalityRhs i :=
  by
  simp [LinearTrustRegionProblem.standardConstraint]

/-- On the inequality side, `standardConstraint` is the residual `aᵢᵀ x - bᵢ`, so the canonical
constraint convention `0 ≤ cᵢ(x)` matches the source inequality `bᵢ ≤ aᵢᵀ x`. -/
theorem standardConstraint_natAdd_eq
    (problem : LinearTrustRegionProblem n me mi) (i : Fin mi) (x : CoordinatePoint n) :
    problem.standardConstraint (Fin.natAdd me i) x =
      Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) x.ofLp i -
        problem.inequalityRhs i := by
  simp [LinearTrustRegionProblem.standardConstraint]

/-- Forgetting the matrix presentation of `problem` produces the canonical Chapter 8 standard
constrained optimization owner with contiguous equality and inequality blocks. -/
def toStandardConstrainedOptimizationProblem
    (problem : LinearTrustRegionProblem n me mi) :
    StandardConstrainedOptimizationProblem n (me + mi) where
  eqCount := me
  eqCount_le := Nat.le_add_right me mi
  objective := fun x ↦ problem.objective (WithLp.toLp 2 x)
  constraint := fun i x ↦ problem.standardConstraint i (WithLp.toLp 2 x)

/-- Pulling the Chapter 8 feasible set back along the Euclidean-space coordinate equivalence
recovers the original linearly constrained feasible set. -/
theorem toStandardConstrainedOptimizationProblem_feasibleSet
    (problem : LinearTrustRegionProblem n me mi) :
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
        problem.toStandardConstrainedOptimizationProblem.feasibleSet =
      problem.feasibleSet := by
  ext x
  have hcoord : (EuclideanSpace.equiv (Fin n) ℝ) x = x.ofLp := rfl
  constructor
  · intro hx
    rw [Set.mem_preimage, StandardConstrainedOptimizationProblem.mem_feasibleSet_iff] at hx
    rw [LinearTrustRegionProblem.mem_feasibleSet_iff]
    constructor
    · ext i
      have hi :
          problem.toStandardConstrainedOptimizationProblem.constraint
              (Fin.castAdd mi i) ((EuclideanSpace.equiv (Fin n) ℝ) x) = 0 :=
        hx.1 (Fin.castAdd mi i) i.is_lt
      have hi_residual :
          Matrix.mulVec (Matrix.transpose problem.equalityMatrix) x.ofLp i -
            problem.equalityRhs i = 0 := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          LinearTrustRegionProblem.standardConstraint_castAdd_eq, hcoord] using hi
      exact sub_eq_zero.mp hi_residual
    · intro i
      have hi :
          0 ≤
            problem.toStandardConstrainedOptimizationProblem.constraint
              (Fin.natAdd me i) ((EuclideanSpace.equiv (Fin n) ℝ) x) :=
        hx.2 (Fin.natAdd me i) (Nat.le_add_right me i.1)
      have hi_residual :
          0 ≤
            Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) x.ofLp i -
              problem.inequalityRhs i := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          LinearTrustRegionProblem.standardConstraint_natAdd_eq, hcoord] using hi
      exact sub_nonneg.mp hi_residual
  · intro hx
    rw [Set.mem_preimage, StandardConstrainedOptimizationProblem.mem_feasibleSet_iff]
    rw [LinearTrustRegionProblem.mem_feasibleSet_iff] at hx
    constructor
    · intro i hi
      have hlt : i.1 < me := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          StandardConstrainedOptimizationProblem.eqIndices] using hi
      let j : Fin me := ⟨i.1, hlt⟩
      have hi_cast : i = Fin.castAdd mi j := by
        ext
        rfl
      have hj :
          Matrix.mulVec (Matrix.transpose problem.equalityMatrix) x.ofLp j -
            problem.equalityRhs j = 0 := by
        exact sub_eq_zero.mpr (by
          simpa [LinearTrustRegionProblem.equalityValues] using congrArg (fun y ↦ y j) hx.1)
      have hj_standard :
          problem.toStandardConstrainedOptimizationProblem.constraint
              (Fin.castAdd mi j) ((EuclideanSpace.equiv (Fin n) ℝ) x) = 0 := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          LinearTrustRegionProblem.standardConstraint_castAdd_eq, hcoord] using hj
      simpa [hi_cast] using hj_standard
    · intro i hi
      have hge : me ≤ i.1 := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          StandardConstrainedOptimizationProblem.ineqIndices] using hi
      let j : Fin mi := by
        refine ⟨i.1 - me, ?_⟩
        have hlt_add : (i.1 - me) + me < mi + me := by
          simpa [Nat.sub_add_cancel hge, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using i.2
        simpa [Nat.add_comm] using Nat.lt_of_add_lt_add_right hlt_add
      have hi_nat : i = Fin.natAdd me j := by
        ext
        simp [j, Nat.add_sub_of_le hge]
      have hj :
          0 ≤
            Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) x.ofLp j -
              problem.inequalityRhs j := by
        simpa [LinearTrustRegionProblem.inequalityValues] using hx.2 j
      have hj_standard :
          0 ≤
            problem.toStandardConstrainedOptimizationProblem.constraint
              (Fin.natAdd me j) ((EuclideanSpace.equiv (Fin n) ℝ) x) := by
        simpa [LinearTrustRegionProblem.toStandardConstrainedOptimizationProblem,
          LinearTrustRegionProblem.standardConstraint_natAdd_eq, hcoord] using hj
      simpa [hi_nat] using hj_standard

/-- Forgetting further to the Chapter 1 owner reuses the canonical Chapter 8 bridge. -/
abbrev toConstrainedOptimizationProblem
    (problem : LinearTrustRegionProblem n me mi) :
    ConstrainedOptimizationProblem n (me + mi)
      problem.toStandardConstrainedOptimizationProblem.eqIndices
      problem.toStandardConstrainedOptimizationProblem.ineqIndices :=
  problem.toStandardConstrainedOptimizationProblem.toConstrainedOptimizationProblem

/-- Evaluating the canonical constrained-problem bridge at `x.ofLp` recovers the source
objective value `problem.objective x`. -/
@[simp] theorem toConstrainedOptimizationProblem_objective_apply
    (problem : LinearTrustRegionProblem n me mi) (x : CoordinatePoint n) :
    problem.toConstrainedOptimizationProblem.objective x.ofLp = problem.objective x := by
  change problem.objective (WithLp.toLp 2 x.ofLp) = problem.objective x
  simp

/-- Evaluating a bridge constraint at `x.ofLp` recovers the source linear residual. -/
@[simp] theorem toConstrainedOptimizationProblem_constraint_apply
    (problem : LinearTrustRegionProblem n me mi) (i : Fin (me + mi)) (x : CoordinatePoint n) :
    problem.toConstrainedOptimizationProblem.constraint i x.ofLp =
      problem.standardConstraint i x := by
  change problem.standardConstraint i (WithLp.toLp 2 x.ofLp) = problem.standardConstraint i x
  simp

/-- Helper for Chapter13 Theorem 13.2.2: on the trailing inequality block, nonnegativity of the
standard Chapter 8 residual is exactly the source inequality
`problem.inequalityRhs i ≤ problem.inequalityValues y i`. -/
theorem standardConstraint_natAdd_nonneg_iff
    (problem : LinearTrustRegionProblem n me mi) (i : Fin mi) (y : CoordinatePoint n) :
    0 ≤ problem.standardConstraint (Fin.natAdd me i) y ↔
      problem.inequalityRhs i ≤ problem.inequalityValues y i := by
  rw [problem.standardConstraint_natAdd_eq]
  simpa [LinearTrustRegionProblem.inequalityValues] using
    (sub_nonneg :
      0 ≤ Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) y.ofLp i -
        problem.inequalityRhs i ↔
          problem.inequalityRhs i ≤
            Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) y.ofLp i)

/-- Helper for Chapter13 Theorem 13.2.2: for a trailing inequality index `Fin.natAdd me i`,
membership in the Chapter 8 active-constraint set is equivalent to vanishing of the corresponding
source inequality residual. -/
theorem natAdd_mem_activeConstraintIndexSet_iff
    (problem : LinearTrustRegionProblem n me mi) (x : CoordinatePoint n) (i : Fin mi) :
    Fin.natAdd me i ∈ problem.toConstrainedOptimizationProblem.activeConstraintIndexSet x.ofLp ↔
      problem.standardConstraint (Fin.natAdd me i) x = 0 := by
  have hiIneq :
      Fin.natAdd me i ∈ problem.toConstrainedOptimizationProblem.ineqIndices := by
    simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem,
      ConstrainedOptimizationProblem.ineqIndices] using
      ((StandardConstrainedOptimizationProblem.mem_ineqIndices_iff
        problem.toStandardConstrainedOptimizationProblem (Fin.natAdd me i)).2
        (Nat.le_add_right me i.1))
  constructor
  · intro hActive
    rcases
        (problem.toConstrainedOptimizationProblem.mem_activeConstraintIndexSet_iff x.ofLp
          (Fin.natAdd me i)).1 hActive with
      hEq | hIneq
    · have hDisj :
          Disjoint problem.toConstrainedOptimizationProblem.eqIndices
            problem.toConstrainedOptimizationProblem.ineqIndices :=
        problem.toConstrainedOptimizationProblem.eqIndices_disjoint_ineqIndices
      exact False.elim (Set.disjoint_left.mp hDisj hEq hiIneq)
    · simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_constraint_apply] using
        hIneq.2
  · intro hZero
    exact
      (problem.toConstrainedOptimizationProblem.mem_activeConstraintIndexSet_iff x.ofLp
        (Fin.natAdd me i)).2 <|
        Or.inr ⟨hiIneq, by
          simpa [LinearTrustRegionProblem.toConstrainedOptimizationProblem_constraint_apply]
            using hZero⟩

/-- A Euclidean-space point is feasible for `problem.toConstrainedOptimizationProblem` exactly
when it is feasible for the original linearly constrained problem. -/
@[simp] theorem mem_toConstrainedOptimizationProblem_iff
    (problem : LinearTrustRegionProblem n me mi) (x : CoordinatePoint n) :
    x.ofLp ∈ problem.toConstrainedOptimizationProblem ↔
      x ∈ problem.feasibleSet := by
  change
      x ∈ (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
          problem.toStandardConstrainedOptimizationProblem.feasibleSet ↔
        x ∈ problem.feasibleSet
  rw [problem.toStandardConstrainedOptimizationProblem_feasibleSet]

/-- Helper for Chapter13 Theorem 13.2.2: transporting the Chapter 13 owner to the Chapter 8
Euclidean objective recovers the original source objective without any extra wrapper. -/
@[simp] theorem toConstrainedOptimizationProblem_euclideanObjective_eq
    (problem : LinearTrustRegionProblem n me mi) :
    problem.toConstrainedOptimizationProblem.euclideanObjective = problem.objective := by
  funext x
  change problem.objective (WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) x)) =
    problem.objective x
  rw [show (EuclideanSpace.equiv (Fin n) ℝ) x = x.ofLp by rfl]

/-- Helper for Chapter13 Theorem 13.2.2: a single affine row residual
`x ↦ a ⬝ᵥ x.ofLp - b` is differentiable at every Euclidean-space point. -/
theorem differentiableAt_affineResidual
    (a : Fin n → ℝ) (b : ℝ) (x : CoordinatePoint n) :
    DifferentiableAt ℝ (fun y : CoordinatePoint n ↦ a ⬝ᵥ y.ofLp - b) x := by
  have hrow :
      (fun y : CoordinatePoint n ↦ a ⬝ᵥ y.ofLp - b) =
        fun y : CoordinatePoint n ↦ inner ℝ (WithLp.toLp 2 a) y - b := by
    funext y
    calc
      a ⬝ᵥ y.ofLp - b = y.ofLp ⬝ᵥ a - b := by rw [dotProduct_comm]
      _ = inner ℝ (WithLp.toLp 2 a) y - b := by
        rw [show y.ofLp ⬝ᵥ a = inner ℝ (WithLp.toLp 2 a) y by
          symm
          simpa using (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 a) y)]
  rw [hrow]
  exact (((InnerProductSpace.toDual ℝ (CoordinatePoint n)) (WithLp.toLp 2 a)).differentiableAt).sub_const b

/-- Helper for Chapter13 Theorem 13.2.2: the Fréchet derivative of the affine residual
`x ↦ a ⬝ᵥ x.ofLp - b` is the fixed row pairing `d ↦ aᵀ d`. -/
theorem fderiv_affineResidual_apply
    (a : Fin n → ℝ) (b : ℝ) (x d : CoordinatePoint n) :
    fderiv ℝ (fun y : CoordinatePoint n ↦ a ⬝ᵥ y.ofLp - b) x d = a ⬝ᵥ d.ofLp := by
  have hrow :
      (fun y : CoordinatePoint n ↦ a ⬝ᵥ y.ofLp - b) =
        fun y : CoordinatePoint n ↦ inner ℝ (WithLp.toLp 2 a) y - b := by
    funext y
    calc
      a ⬝ᵥ y.ofLp - b = y.ofLp ⬝ᵥ a - b := by rw [dotProduct_comm]
      _ = inner ℝ (WithLp.toLp 2 a) y - b := by
        rw [show y.ofLp ⬝ᵥ a = inner ℝ (WithLp.toLp 2 a) y by
          symm
          simpa using (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 a) y)]
  rw [hrow]
  have hfd :
      HasFDerivAt
        (fun y : CoordinatePoint n ↦ inner ℝ (WithLp.toLp 2 a) y - b)
        ((InnerProductSpace.toDual ℝ (CoordinatePoint n)) (WithLp.toLp 2 a))
        x := by
    simpa using
      ((((InnerProductSpace.toDual ℝ (CoordinatePoint n)) (WithLp.toLp 2 a)).hasFDerivAt).sub_const b)
  calc
    fderiv ℝ (fun y : CoordinatePoint n ↦ inner ℝ (WithLp.toLp 2 a) y - b) x d
        = ((InnerProductSpace.toDual ℝ (CoordinatePoint n)) (WithLp.toLp 2 a)) d := by
            rw [hfd.fderiv]
    _ = inner ℝ (WithLp.toLp 2 a) d := rfl
    _ = d.ofLp ⬝ᵥ a := by
          simpa [real_inner_comm] using
            (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 a) d)
    _ = a ⬝ᵥ d.ofLp := by rw [dotProduct_comm]

/-- Helper for Chapter13 Theorem 13.2.2: a single affine row residual
`x ↦ a ⬝ᵥ x.ofLp - b` is continuous at every Euclidean-space point. -/
theorem continuousAt_affineResidual
    (a : Fin n → ℝ) (b : ℝ) (x : CoordinatePoint n) :
    ContinuousAt (fun y : CoordinatePoint n ↦ a ⬝ᵥ y.ofLp - b) x :=
  (differentiableAt_affineResidual a b x).continuousAt

/-- Helper for Chapter13 Theorem 13.2.2: each source affine constraint row is continuous as a
function on the Euclidean-space point owner. -/
theorem continuousAt_standardConstraint
    (problem : LinearTrustRegionProblem n me mi) (i : Fin (me + mi)) (x : CoordinatePoint n) :
    ContinuousAt (fun y : CoordinatePoint n ↦ problem.standardConstraint i y) x := by
  cases hsum : finSumFinEquiv.symm i with
  | inl j =>
      have hcoord :
          ∀ y : CoordinatePoint n,
            Matrix.mulVec (Matrix.transpose problem.equalityMatrix) y.ofLp j =
              (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp := by
        intro y
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun z : Fin me → ℝ ↦ z j)
            (Matrix.mulVec_transpose problem.equalityMatrix y.ofLp)
      have hEq :
          (fun y : CoordinatePoint n ↦ problem.standardConstraint i y) =
            fun y : CoordinatePoint n ↦ (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp -
              problem.equalityRhs j := by
        funext y
        simp [LinearTrustRegionProblem.standardConstraint, hsum]
        exact hcoord y
      rw [hEq]
      exact
        continuousAt_affineResidual
          (fun l : Fin n ↦ problem.equalityMatrix l j)
          (problem.equalityRhs j)
          x
  | inr j =>
      have hcoord :
          ∀ y : CoordinatePoint n,
            Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) y.ofLp j =
              (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp := by
        intro y
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun z : Fin mi → ℝ ↦ z j)
            (Matrix.mulVec_transpose problem.inequalityMatrix y.ofLp)
      have hIneq :
          (fun y : CoordinatePoint n ↦ problem.standardConstraint i y) =
            fun y : CoordinatePoint n ↦ (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp -
              problem.inequalityRhs j := by
        funext y
        simp [LinearTrustRegionProblem.standardConstraint, hsum]
        exact hcoord y
      rw [hIneq]
      exact
        continuousAt_affineResidual
          (fun l : Fin n ↦ problem.inequalityMatrix l j)
          (problem.inequalityRhs j)
          x

/-- Helper for Chapter13 Theorem 13.2.2: the affine Chapter 8 bridge attached to
`problem` has differentiable constraints at every point. -/
theorem toConstrainedOptimizationProblem_hasConstraintGradientsAt
    (problem : LinearTrustRegionProblem n me mi) (xStar : CoordinatePoint n) :
    problem.toConstrainedOptimizationProblem.HasConstraintGradientsAt xStar.ofLp := by
  intro i
  have hEuclidean :
      DifferentiableAt ℝ (fun x : CoordinatePoint n ↦ problem.standardConstraint i x) xStar := by
    cases hsum : finSumFinEquiv.symm i with
    | inl j =>
        have hcoord :
            ∀ x : CoordinatePoint n,
              Matrix.mulVec (Matrix.transpose problem.equalityMatrix) x.ofLp j =
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ x.ofLp := by
          intro x
          simpa [Matrix.vecMul, dotProduct_comm] using
            congrArg (fun y : Fin me → ℝ ↦ y j)
              (Matrix.mulVec_transpose problem.equalityMatrix x.ofLp)
        have hEq :
            (fun x : CoordinatePoint n ↦ problem.standardConstraint i x) =
              fun x : CoordinatePoint n ↦ (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ x.ofLp -
                problem.equalityRhs j := by
          funext x
          simp [LinearTrustRegionProblem.standardConstraint, hsum]
          exact hcoord x
        rw [hEq]
        exact differentiableAt_affineResidual
          (fun l : Fin n ↦ problem.equalityMatrix l j)
          (problem.equalityRhs j)
          xStar
    | inr j =>
        have hcoord :
            ∀ x : CoordinatePoint n,
              Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) x.ofLp j =
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ x.ofLp := by
          intro x
          simpa [Matrix.vecMul, dotProduct_comm] using
            congrArg (fun y : Fin mi → ℝ ↦ y j)
              (Matrix.mulVec_transpose problem.inequalityMatrix x.ofLp)
        have hIneq :
            (fun x : CoordinatePoint n ↦ problem.standardConstraint i x) =
              fun x : CoordinatePoint n ↦ (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ x.ofLp -
                problem.inequalityRhs j := by
          funext x
          simp [LinearTrustRegionProblem.standardConstraint, hsum]
          exact hcoord x
        rw [hIneq]
        exact differentiableAt_affineResidual
          (fun l : Fin n ↦ problem.inequalityMatrix l j)
          (problem.inequalityRhs j)
          xStar
  have hEuclideanBridge :
      DifferentiableAt ℝ (problem.toConstrainedOptimizationProblem.euclideanConstraint i) xStar := by
    have hEq :
        problem.toConstrainedOptimizationProblem.euclideanConstraint i =
          fun x : CoordinatePoint n ↦ problem.standardConstraint i x := by
      funext x
      change
        problem.standardConstraint i
            (WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) x)) =
          problem.standardConstraint i x
      exact congrArg (problem.standardConstraint i) (WithLp.toLp_ofLp 2 x)
    rw [hEq]
    exact hEuclidean
  exact
    (problem.toConstrainedOptimizationProblem.differentiableAt_euclideanConstraint_iff
      i xStar.ofLp).1 (by simpa using hEuclideanBridge)

/-- Helper for Chapter13 Theorem 13.2.2: every standard affine constraint satisfies the expected
increment formula along a line segment, and the slope is exactly the Chapter 8 linearized
constraint pairing. -/
theorem standardConstraint_add_smul_eq
    (problem : LinearTrustRegionProblem n me mi) (i : Fin (me + mi))
    (x d : CoordinatePoint n) (t : ℝ) :
    problem.standardConstraint i (x + t • d) =
      problem.standardConstraint i x +
        t * problem.toConstrainedOptimizationProblem.linearizedConstraintPairing
          x.ofLp d.ofLp i := by
  cases hsum : finSumFinEquiv.symm i with
  | inl j =>
      have hcoord (y : CoordinatePoint n) :
          Matrix.mulVec (Matrix.transpose problem.equalityMatrix) y.ofLp j =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp := by
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun z : Fin me → ℝ ↦ z j)
            (Matrix.mulVec_transpose problem.equalityMatrix y.ofLp)
      have hconstraint (y : CoordinatePoint n) :
          problem.standardConstraint i y =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp - problem.equalityRhs j := by
        simp [LinearTrustRegionProblem.standardConstraint, hsum, hcoord y]
      have hpair :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing
              x.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun y : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp - problem.equalityRhs j) by
              funext y
              change problem.standardConstraint i y =
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ y.ofLp - problem.equalityRhs j
              exact hconstraint y]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.equalityMatrix l j)
            (problem.equalityRhs j)
            x
            d)
      calc
        problem.standardConstraint i (x + t • d)
            = ((fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ (x + t • d).ofLp -
                problem.equalityRhs j) := by
                  rw [hconstraint]
        _ = ((fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ x.ofLp - problem.equalityRhs j) +
              t * ((fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ d.ofLp) := by
                simp [dotProduct_add, dotProduct_smul, sub_eq_add_neg, add_assoc, add_left_comm,
                  add_comm, mul_assoc, mul_left_comm, mul_comm]
        _ = problem.standardConstraint i x +
              t * problem.toConstrainedOptimizationProblem.linearizedConstraintPairing
                x.ofLp d.ofLp i := by
              rw [hconstraint x, hpair]
  | inr j =>
      have hcoord (y : CoordinatePoint n) :
          Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) y.ofLp j =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp := by
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun z : Fin mi → ℝ ↦ z j)
            (Matrix.mulVec_transpose problem.inequalityMatrix y.ofLp)
      have hconstraint (y : CoordinatePoint n) :
          problem.standardConstraint i y =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp -
              problem.inequalityRhs j := by
        simp [LinearTrustRegionProblem.standardConstraint, hsum, hcoord y]
      have hpair :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing
              x.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun y : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp -
                  problem.inequalityRhs j) by
              funext y
              change problem.standardConstraint i y =
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ y.ofLp -
                  problem.inequalityRhs j
              exact hconstraint y]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.inequalityMatrix l j)
            (problem.inequalityRhs j)
            x
            d)
      calc
        problem.standardConstraint i (x + t • d)
            = ((fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ (x + t • d).ofLp -
                problem.inequalityRhs j) := by
                  rw [hconstraint]
        _ = ((fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ x.ofLp -
                problem.inequalityRhs j) +
                t * ((fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ d.ofLp) := by
                  simp [dotProduct_add, dotProduct_smul, sub_eq_add_neg, add_assoc, add_left_comm,
                    add_comm, mul_assoc, mul_left_comm, mul_comm]
        _ = problem.standardConstraint i x +
              t * problem.toConstrainedOptimizationProblem.linearizedConstraintPairing
                x.ofLp d.ofLp i := by
              rw [hconstraint x, hpair]

/-- Helper for Chapter13 Theorem 13.2.2: for the affine Chapter 13 constraints, the Chapter 8
linearized constraint pairing depends only on the direction and not on the base point. -/
theorem linearizedConstraintPairing_eq_of_affineBasePoint
    (problem : LinearTrustRegionProblem n me mi) (i : Fin (me + mi))
    (x y d : CoordinatePoint n) :
    problem.toConstrainedOptimizationProblem.linearizedConstraintPairing x.ofLp d.ofLp i =
      problem.toConstrainedOptimizationProblem.linearizedConstraintPairing y.ofLp d.ofLp i := by
  cases hsum : finSumFinEquiv.symm i with
  | inl j =>
      have hcoord (z : CoordinatePoint n) :
          Matrix.mulVec (Matrix.transpose problem.equalityMatrix) z.ofLp j =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp := by
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun u : Fin me → ℝ ↦ u j)
            (Matrix.mulVec_transpose problem.equalityMatrix z.ofLp)
      have hconstraint (z : CoordinatePoint n) :
          problem.standardConstraint i z =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp - problem.equalityRhs j := by
        simp [LinearTrustRegionProblem.standardConstraint, hsum, hcoord z]
      have hx :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing x.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun z : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp - problem.equalityRhs j) by
              funext z
              change problem.standardConstraint i z =
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp - problem.equalityRhs j
              exact hconstraint z]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.equalityMatrix l j)
            (problem.equalityRhs j)
            x
            d)
      have hy :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing y.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun z : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp - problem.equalityRhs j) by
              funext z
              change problem.standardConstraint i z =
                (fun l : Fin n ↦ problem.equalityMatrix l j) ⬝ᵥ z.ofLp - problem.equalityRhs j
              exact hconstraint z]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.equalityMatrix l j)
            (problem.equalityRhs j)
            y
            d)
      rw [hx, hy]
  | inr j =>
      have hcoord (z : CoordinatePoint n) :
          Matrix.mulVec (Matrix.transpose problem.inequalityMatrix) z.ofLp j =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp := by
        simpa [Matrix.vecMul, dotProduct_comm] using
          congrArg (fun u : Fin mi → ℝ ↦ u j)
            (Matrix.mulVec_transpose problem.inequalityMatrix z.ofLp)
      have hconstraint (z : CoordinatePoint n) :
          problem.standardConstraint i z =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp -
              problem.inequalityRhs j := by
        simp [LinearTrustRegionProblem.standardConstraint, hsum, hcoord z]
      have hx :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing x.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun z : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp -
                  problem.inequalityRhs j) by
              funext z
              change problem.standardConstraint i z =
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp -
                  problem.inequalityRhs j
              exact hconstraint z]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.inequalityMatrix l j)
            (problem.inequalityRhs j)
            x
            d)
      have hy :
          problem.toConstrainedOptimizationProblem.linearizedConstraintPairing y.ofLp d.ofLp i =
            (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ d.ofLp := by
        rw [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq_euclideanConstraint]
        rw [show problem.toConstrainedOptimizationProblem.euclideanConstraint i =
              (fun z : CoordinatePoint n ↦
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp -
                  problem.inequalityRhs j) by
              funext z
              change problem.standardConstraint i z =
                (fun l : Fin n ↦ problem.inequalityMatrix l j) ⬝ᵥ z.ofLp -
                  problem.inequalityRhs j
              exact hconstraint z]
        simpa using
          (LinearTrustRegionProblem.fderiv_affineResidual_apply
            (fun l : Fin n ↦ problem.inequalityMatrix l j)
            (problem.inequalityRhs j)
            y
            d)
      rw [hx, hy]

end LinearTrustRegionProblem

end
