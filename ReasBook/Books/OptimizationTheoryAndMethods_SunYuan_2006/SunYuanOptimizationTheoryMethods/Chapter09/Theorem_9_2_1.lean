/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_1
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_18
import SunYuanOptimizationTheoryMethods.Chapter09.Definition_9_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_1

open Matrix
open scoped Gradient

noncomputable section

namespace QuadraticProgram

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "EqMultiplier" => EuclideanSpace ℝ (Fin me)
local notation "IneqMultiplier" => EuclideanSpace ℝ (Fin mi)
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ

-- Domain-style sampling:
-- * primary domain: quadratic-program duality with the explicit source dual problem
-- * inspected owner declarations:
--   `ConstrainedOptimizationProblem.lagrangian`,
--   `ConstrainedOptimizationProblem.IsDualSolution`, and
--   `ConstrainedOptimizationProblem.IsDualOptimalPair` from Chapter 8,
--   together with the Chapter 9 owner `QuadraticProgram`
-- * best owner abstraction here: the source-facing Chapter 9 owner `QuadraticProgram`, while
--   the split-multiplier/Lagrangian owner surface and the positive-definite explicit dual
--   objective follow the Chapter 8 duality API shape
-- * layer triage:
--   source-facing: `Multiplier`, `Λ[P]`, `ℒ[P]`, `DualVariable`, `SatisfiesDualStationarity`,
--   and `IsDualFeasible`
--   core/canonical: `P.dualObjective hG dual` and `P.IsDualSolution hG dual`
--   bridge/view: `multiplierVector` and `dualFeasibleSet`

/-- The split multiplier type `(λeq, λineq)` used throughout Chapter 9 quadratic-program
duality. -/
abbrev Multiplier (me mi : ℕ) := EuclideanSpace ℝ (Fin me) × EuclideanSpace ℝ (Fin mi)

local notation "Multiplier" => QuadraticProgram.Multiplier me mi

/-- The Chapter 8 multiplier vector corresponding to the split equality/inequality pair
`(λeq, λineq)`. -/
abbrev multiplierVector (mult : Multiplier) : Fin (me + mi) → ℝ :=
  Fin.append mult.1 mult.2

@[simp] theorem multiplierVector_castAdd (mult : Multiplier) (i : Fin me) :
    multiplierVector mult (Fin.castAdd mi i) = mult.1 i := by
  simp [QuadraticProgram.multiplierVector]

@[simp] theorem multiplierVector_natAdd (mult : Multiplier) (i : Fin mi) :
    multiplierVector mult (Fin.natAdd me i) = mult.2 i := by
  simp [QuadraticProgram.multiplierVector]

/-- The admissible multiplier set `Λ` consists of arbitrary equality multipliers together with
nonnegative inequality multipliers. -/
def admissibleMultiplierSet (_ : QuadraticProgram n me mi) : Set Multiplier :=
  {mult | ∀ i : Fin mi, 0 ≤ mult.2 i}

/-- Membership in `Λ[P]` is exactly nonnegativity of the inequality multipliers. -/
theorem mem_admissibleMultiplierSet_iff
    (P : QuadraticProgram n me mi) (mult : Multiplier) :
    mult ∈ admissibleMultiplierSet P ↔ ∀ i : Fin mi, 0 ≤ mult.2 i :=
  Iff.rfl

/-- The Lagrangian `ℒ(x, λeq, λineq)` of the quadratic program `P`, viewed through the canonical
Chapter 8 constrained-problem owner. -/
abbrev lagrangian (P : QuadraticProgram n me mi) (x : Point) (mult : Multiplier) : ℝ :=
  ConstrainedOptimizationProblem.lagrangian
    P.toConstrainedOptimizationProblem
    (pointEquiv x)
    (multiplierVector mult)

/-- The admissible multiplier set of `P` is written `Λ[P]`. -/
scoped[QuadraticProgram] notation "Λ[" P "]" => admissibleMultiplierSet P

/-- The Lagrangian of `P` is written `ℒ[P]`, so its value at `(x, mult)` is `ℒ[P] x mult`. -/
scoped[QuadraticProgram] notation:max "ℒ[" P "]" => lagrangian P

open scoped QuadraticProgram

/-- Expanding `ℒ[P] x (λeq, λineq)` recovers the source formula. -/
theorem lagrangian_eq
    (P : QuadraticProgram n me mi) (x : Point) (mult : Multiplier) :
    ℒ[P] x mult =
      P.objective x - dotProduct mult.1 (P.Aeq.mulVec x - P.beq) -
        dotProduct mult.2 (P.Aineq.mulVec x - P.bineq) := by
  -- Expand the Chapter 8 Lagrangian and split the combined multiplier sum into the equality
  -- and inequality blocks.
  rw [QuadraticProgram.lagrangian, ConstrainedOptimizationProblem.lagrangian_eq]
  change
    P.objective x -
        ∑ i : Fin (me + mi), multiplierVector mult i * P.standardConstraint i x =
      P.objective x - dotProduct mult.1 (P.Aeq.mulVec x - P.beq) -
        dotProduct mult.2 (P.Aineq.mulVec x - P.bineq)
  rw [← Equiv.sum_comp finSumFinEquiv]
  rw [Fintype.sum_sum_type]
  simp only [dotProduct, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    multiplierVector_castAdd, multiplierVector_natAdd, P.standardConstraint_castAdd_eq,
    P.standardConstraint_natAdd_eq]
  -- Reassociate the two correction sums into the textbook `- dotProduct ... - dotProduct ...`
  -- shape.
  simp [sub_eq_add_neg, add_assoc, add_comm]

/-- Helper for Chapter09 Theorem 9.2.1: at a feasible primal point, every admissible multiplier
can only lower the Chapter 9 Lagrangian. -/
theorem lagrangian_le_objective_of_feasible_of_mem_admissibleMultiplierSet
    (P : QuadraticProgram n me mi) {x : Point} {mult : Multiplier}
    (hx : x ∈ P.feasibleSet) (hmult : mult ∈ Λ[P]) :
    ℒ[P] x mult ≤ P.objective x := by
  rcases (P.mem_feasibleSet_iff x).1 hx with ⟨hEq, hIneq⟩
  have hmult_nonneg : ∀ i : Fin mi, 0 ≤ mult.2 i :=
    (P.mem_admissibleMultiplierSet_iff mult).1 hmult
  have hEqTerm : dotProduct mult.1 (P.Aeq.mulVec x - P.beq) = 0 := by
    -- The equality residual vanishes at every feasible point.
    simp [hEq]
  have hIneqTerm :
      0 ≤ dotProduct mult.2 (P.Aineq.mulVec x - P.bineq) := by
    -- Feasibility and admissibility make each inequality summand nonnegative.
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hmult_nonneg i) (sub_nonneg.mpr (hIneq i))
  -- Expand the Lagrangian and drop the nonnegative correction terms.
  rw [lagrangian_eq, hEqTerm]
  linarith

/-- A dual variable for `P`, bundling the equality multipliers, the inequality multipliers, and
the auxiliary vector `y` from `(9.2.8)`-`(9.2.10)`. -/
structure DualVariable (P : QuadraticProgram n me mi) where
  eqMultiplier : EqMultiplier
  ineqMultiplier : IneqMultiplier
  y : Point

/-- The split multiplier pair underlying a Chapter 9 dual variable. -/
abbrev DualVariable.multiplier {P : QuadraticProgram n me mi} (dual : DualVariable P) :
    Multiplier :=
  (dual.eqMultiplier, dual.ineqMultiplier)

/-- A dual variable satisfies the stationarity relation from `(9.2.9)` when the auxiliary vector
`y` matches the affine combination of constraint normals minus `g`. -/
def SatisfiesDualStationarity (P : QuadraticProgram n me mi) (dual : DualVariable P) : Prop :=
  P.Aeqᵀ *ᵥ dual.eqMultiplier + P.Aineqᵀ *ᵥ dual.ineqMultiplier = dual.y + P.g

/-- A dual variable is feasible when it satisfies the stationarity relation from `(9.2.9)` and
the nonnegativity constraint from `(9.2.10)`. -/
def IsDualFeasible (P : QuadraticProgram n me mi) (dual : DualVariable P) : Prop :=
  P.SatisfiesDualStationarity dual ∧
    dual.multiplier ∈ Λ[P]

/-- Dual feasibility includes the stationarity relation `(9.2.9)`. -/
theorem IsDualFeasible.stationarity
    {P : QuadraticProgram n me mi} {dual : DualVariable P} (h : P.IsDualFeasible dual) :
    P.SatisfiesDualStationarity dual :=
  h.1

/-- Dual feasibility includes the multiplier nonnegativity condition `(9.2.10)`. -/
theorem IsDualFeasible.nonneg
    {P : QuadraticProgram n me mi} {dual : DualVariable P} (h : P.IsDualFeasible dual) :
    ∀ i : Fin mi, 0 ≤ dual.ineqMultiplier i :=
  (P.mem_admissibleMultiplierSet_iff dual.multiplier).1 h.2

/-- The stationarity/nonnegativity constraint set appearing in the dual problem
`(9.2.8)`-`(9.2.10)`. -/
def dualFeasibleSet (P : QuadraticProgram n me mi) : Set (DualVariable P) :=
  {dual | P.IsDualFeasible dual}

/-- Membership in `P.dualFeasibleSet` is exactly dual feasibility. -/
theorem mem_dualFeasibleSet_iff
    (P : QuadraticProgram n me mi) (dual : DualVariable P) :
    dual ∈ P.dualFeasibleSet ↔ P.IsDualFeasible dual :=
  Iff.rfl

/-- The dual objective from `(9.2.8)` for the positive-definite quadratic program `P` and the
dual variable `dual`. -/
def dualObjective
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) (dual : DualVariable P) : ℝ :=
  letI : Invertible P.G := hG.isUnit.invertible
  dotProduct P.beq dual.eqMultiplier + dotProduct P.bineq dual.ineqMultiplier -
    (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y)

/-- A dual solution of `(9.2.8)`-`(9.2.10)` for the positive-definite quadratic program `P` is a
dual-feasible variable maximizing the positive-definite dual objective over the dual-feasible
set. -/
def IsDualSolution
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) (dual : DualVariable P) : Prop :=
  P.IsDualFeasible dual ∧ IsMaxOn (P.dualObjective hG) P.dualFeasibleSet dual

/-- `P.IsDualSolution dual` unfolds to dual feasibility together with maximality of the dual
objective on `P.dualFeasibleSet`. -/
theorem isDualSolution_iff
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) (dual : DualVariable P) :
    P.IsDualSolution hG dual ↔
      P.IsDualFeasible dual ∧
        ∀ dual' : DualVariable P,
          P.IsDualFeasible dual' →
            P.dualObjective hG dual' ≤ P.dualObjective hG dual := by
  rw [IsDualSolution]
  constructor
  · rintro ⟨hfeasible, hmax⟩
    exact ⟨hfeasible, isMaxOn_iff.mp hmax⟩
  · rintro ⟨hfeasible, hmax⟩
    exact ⟨hfeasible, isMaxOn_iff.mpr hmax⟩

/-- Helper for Chapter09 Theorem 9.2.1: the Chapter 8 Euclidean-stationarity clause is exactly
the Chapter 9 source matrix stationarity equation for the split multiplier pair. -/
theorem euclideanLagrangianStationarity_iff_matrixStationarity
    (P : QuadraticProgram n me mi) (x : Point) (mult : Multiplier) :
    ∇ (P.toConstrainedOptimizationProblem.euclideanLagrangian (multiplierVector mult))
        (WithLp.toLp 2 (pointEquiv x)) = 0 ↔
      P.Aeqᵀ *ᵥ mult.1 + P.Aineqᵀ *ᵥ mult.2 = P.G.mulVec x + P.g := by
  -- Rewrite the Chapter 8 gradient once, then compare coordinates in the source matrix model.
  have hgrad :
      ∇ (P.toConstrainedOptimizationProblem.euclideanLagrangian (multiplierVector mult))
          (WithLp.toLp 2 (pointEquiv x)) =
        P.g + Matrix.toEuclideanLin P.G x -
          WithLp.toLp 2
            (P.Aeq.transpose.mulVec (fun i : Fin me ↦ multiplierVector mult (Fin.castAdd mi i)) +
              P.Aineq.transpose.mulVec (fun i : Fin mi ↦ multiplierVector mult (Fin.natAdd me i))) := by
    simpa [QuadraticProgram.pointEquiv_toLp x] using
      P.toConstrainedOptimizationProblem_euclideanLagrangianGradient_eq x (multiplierVector mult)
  rw [hgrad]
  constructor
  · intro h
    have h' :
        P.g + Matrix.toEuclideanLin P.G x =
          WithLp.toLp 2
            (P.Aeq.transpose.mulVec (fun i : Fin me ↦ multiplierVector mult (Fin.castAdd mi i)) +
              P.Aineq.transpose.mulVec (fun i : Fin mi ↦ multiplierVector mult (Fin.natAdd me i))) := by
      simpa [sub_eq_zero] using h
    ext k
    have hk := congrFun (congrArg pointEquiv h'.symm) k
    simpa [QuadraticProgram.multiplierVector, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      add_comm, add_left_comm, add_assoc] using hk
  · intro h
    have h' :
        WithLp.toLp 2
            (P.Aeq.transpose.mulVec (fun i : Fin me ↦ multiplierVector mult (Fin.castAdd mi i)) +
              P.Aineq.transpose.mulVec (fun i : Fin mi ↦ multiplierVector mult (Fin.natAdd me i))) =
          P.g + Matrix.toEuclideanLin P.G x := by
      ext k
      have hk := congrFun h k
      simpa [QuadraticProgram.multiplierVector, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        add_comm, add_left_comm, add_assoc] using hk
    simpa [sub_eq_zero] using h'.symm

/-- Helper for Chapter09 Theorem 9.2.1: pairing a matrix-vector product against a point can be
rewritten by moving the matrix to the transpose side. -/
lemma dotProduct_mulVec_eq_transpose_mulVec
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : Point) :
    dotProduct u (A.mulVec v) = dotProduct (A.transpose.mulVec u) v := by
  -- Expand both sides to the same finite double sum over the matrix entries.
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter09 Theorem 9.2.1: pairing the matrix stationarity equation against a point
rewrites the split multiplier contributions into the `y + g` side. -/
lemma stationarityPairing_eq
    (P : QuadraticProgram n me mi) {dual : DualVariable P}
    (hstation : P.SatisfiesDualStationarity dual) (x : Point) :
    dotProduct dual.eqMultiplier (P.Aeq.mulVec x) +
        dotProduct dual.ineqMultiplier (P.Aineq.mulVec x) =
      dotProduct dual.y x + dotProduct P.g x := by
  -- Pair the source matrix stationarity equation with `x` and rewrite both transpose pairings
  -- back to the source `A.mulVec x` expressions.
  have hstation' :
      P.Aeqᵀ *ᵥ dual.eqMultiplier + P.Aineqᵀ *ᵥ dual.ineqMultiplier = dual.y + P.g := by
    simpa [QuadraticProgram.SatisfiesDualStationarity] using hstation
  have hpair := congrArg (fun z : Fin n → ℝ ↦ z ⬝ᵥ x.ofLp) hstation'
  rw [add_dotProduct,
    ← dotProduct_mulVec_eq_transpose_mulVec (A := P.Aeq) dual.eqMultiplier x,
    ← dotProduct_mulVec_eq_transpose_mulVec (A := P.Aineq) dual.ineqMultiplier x,
    add_dotProduct] at hpair
  exact hpair

/-- Helper for Chapter09 Theorem 9.2.1: once the auxiliary vector is `G x`, stationarity
identifies the explicit Chapter 9 dual objective with the Chapter 9 Lagrangian at `x`. -/
lemma dualObjective_eq_lagrangian_of_y_eq_mulVec
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {dual : DualVariable P} {x : Point}
    (hstation : P.SatisfiesDualStationarity dual) (hy : dual.y = P.G.mulVec x) :
    P.dualObjective hG dual = ℒ[P] x dual.multiplier := by
  letI : Invertible P.G := hG.isUnit.invertible
  have hinvMul : (⅟ P.G).mulVec (P.G.mulVec x) = x := by
    -- Rewrite `G⁻¹ (G x)` by applying the matrix inverse identity to `x`.
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.mulVec x)
        (Matrix.nonsing_inv_mul P.G hG.isUnit)
  have hpair :
      dotProduct dual.eqMultiplier (P.Aeq.mulVec x) +
          dotProduct dual.ineqMultiplier (P.Aineq.mulVec x) =
        dotProduct (P.G.mulVec x) x + dotProduct P.g x := by
    -- Route correction: use the new scalar pairing bridge before any algebra, so the proof
    -- stays on the owner-level `Point` surface instead of reopening old transport normal forms.
    simpa [hy] using P.stationarityPairing_eq hstation x
  have hquad : dotProduct x (P.G.mulVec x) = dotProduct (P.G.mulVec x) x := by
    rw [dotProduct_comm]
  -- Expand both owner formulas once and let linear arithmetic close the scalar identity.
  rw [QuadraticProgram.dualObjective, QuadraticProgram.lagrangian_eq, P.objective_eq,
    dotProduct_sub, dotProduct_sub]
  rw [hquad, hy, hinvMul, dotProduct_comm P.beq dual.eqMultiplier,
    dotProduct_comm P.bineq dual.ineqMultiplier]
  linarith

/-- Helper for Chapter09 Theorem 9.2.1: feasibility plus coordinatewise complementary
slackness rewrites the Chapter 9 Lagrangian value back to the primal objective. -/
lemma lagrangian_eq_objective_of_feasible_of_complementarySlackness
    (P : QuadraticProgram n me mi) {x : Point} {mult : Multiplier}
    (hx : x ∈ P.feasibleSet)
    (hcompl : ∀ i : Fin mi, mult.2 i * ((P.Aineq.mulVec x) i - P.bineq i) = 0) :
    ℒ[P] x mult = P.objective x := by
  rcases (P.mem_feasibleSet_iff x).1 hx with ⟨hEq, hIneq⟩
  have hEqTerm : dotProduct mult.1 (P.Aeq.mulVec x - P.beq) = 0 := by
    -- Feasibility makes every equality residual vanish.
    simp [hEq]
  have hIneqTerm : dotProduct mult.2 (P.Aineq.mulVec x - P.bineq) = 0 := by
    -- Complementary slackness kills every inequality summand in the remaining dot product.
    rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [hIneq i] using hcompl i
  -- Expand the Chapter 9 Lagrangian and remove the zero correction terms.
  rw [QuadraticProgram.lagrangian_eq, hEqTerm, hIneqTerm]
  ring

/-- Helper for Chapter09 Theorem 9.2.1: under stationarity, primal equality feasibility, and a
compatible center `x0` with `dual.y = G x0`, the primal-dual gap splits into the nonnegative
inequality penalty plus a centered quadratic energy. -/
lemma objective_sub_dualObjective_eq_ineqPenalty_add_energy
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {dual : DualVariable P} (hstation : P.SatisfiesDualStationarity dual)
    {x x0 : Point} (hEq : P.Aeq.mulVec x = P.beq) (hy0 : dual.y = P.G.mulVec x0) :
    P.objective x - P.dualObjective hG dual =
      dotProduct dual.ineqMultiplier (P.Aineq.mulVec x - P.bineq) +
        (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
  letI : Invertible P.G := hG.isUnit.invertible
  have hyInv0 : (⅟ P.G).mulVec dual.y = x0 := by
    -- Rewrite the compatible center `x0` from `dual.y = G x0` using the inverse identity once.
    rw [hy0]
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.mulVec x0) (invOf_mul_self P.G)
  have hEqTerm : dotProduct P.beq dual.eqMultiplier =
      dotProduct dual.eqMultiplier (P.Aeq.mulVec x) := by
    -- Equality feasibility identifies the equality part of the dual objective with its
    -- stationarity pairing at `x`.
    calc
      dotProduct P.beq dual.eqMultiplier = dotProduct dual.eqMultiplier P.beq := by
        rw [dotProduct_comm]
      _ = dotProduct dual.eqMultiplier (P.Aeq.mulVec x) := by
        rw [hEq]
  have hGTranspose : P.G.transpose = P.G := by
    simpa [Matrix.IsSymm] using P.hG_symm
  have hcrossLeft : dotProduct x0 (P.G.mulVec x) = dotProduct dual.y x := by
    -- Symmetry moves `G` across the pairing and then uses `dual.y = G x0`.
    calc
      dotProduct x0 (P.G.mulVec x) = dotProduct (P.G.transpose.mulVec x0) x := by
        exact dotProduct_mulVec_eq_transpose_mulVec (A := P.G) x0 x
      _ = dotProduct (P.G.mulVec x0) x := by
        rw [hGTranspose]
      _ = dotProduct dual.y x := by rw [hy0]
  have hcrossRight : dotProduct x (P.G.mulVec x0) = dotProduct dual.y x := by
    -- The second mixed term is the same compatible pairing written from the other side.
    rw [hy0, dotProduct_comm]
  have hquad0 : dotProduct x0 (P.G.mulVec x0) =
      dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
    -- The quadratic term at the center is exactly the inverse-energy of `dual.y`.
    calc
      dotProduct x0 (P.G.mulVec x0) = dotProduct (P.G.mulVec x0) x0 := by
        rw [dotProduct_comm]
      _ = dotProduct dual.y x0 := by rw [hy0]
      _ = dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by rw [hyInv0]
  have henergy :
      (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) =
        (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) - dotProduct dual.y x +
          (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
    -- Expand the centered quadratic form and collapse both mixed terms to the same
    -- `dual.y`-pairing.
    change (1 / 2 : ℝ) * dotProduct (x.ofLp - x0.ofLp) (P.G *ᵥ (x.ofLp - x0.ofLp)) =
        (1 / 2 : ℝ) * dotProduct x.ofLp (P.G *ᵥ x.ofLp) - dotProduct dual.y.ofLp x.ofLp +
          (1 / 2 : ℝ) * dotProduct dual.y.ofLp (⅟ P.G *ᵥ dual.y.ofLp)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hcrossLeft, hcrossRight, hquad0]
    ring
  have hpair := P.stationarityPairing_eq hstation x
  -- Route correction: use the owner-level stationarity pairing and the centered quadratic
  -- expansion directly, instead of reopening the older completed-square Lagrangian route.
  calc
    P.objective x - P.dualObjective hG dual
        = (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) +
            (dotProduct dual.eqMultiplier (P.Aeq.mulVec x) +
              dotProduct dual.ineqMultiplier (P.Aineq.mulVec x) - dotProduct dual.y x) -
            dotProduct dual.eqMultiplier (P.Aeq.mulVec x) -
            dotProduct dual.ineqMultiplier P.bineq +
            (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y) := by
              rw [QuadraticProgram.dualObjective, P.objective_eq, hEqTerm,
                dotProduct_comm P.bineq dual.ineqMultiplier]
              linarith
    _ = dotProduct dual.ineqMultiplier (P.Aineq.mulVec x - P.bineq) +
          ((1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) - dotProduct dual.y x +
            (1 / 2 : ℝ) * dotProduct dual.y ((⅟ P.G).mulVec dual.y)) := by
              rw [dotProduct_sub]
              ring
    _ = dotProduct dual.ineqMultiplier (P.Aineq.mulVec x - P.bineq) +
          (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
              rw [← henergy]

/-- Helper for Chapter09 Theorem 9.2.1: every dual-feasible Chapter 9 dual variable gives a
lower bound on the primal objective at each feasible primal point. -/
lemma dualObjective_le_objective_of_isDualFeasible_of_feasible
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {dual : DualVariable P} (hdual : P.IsDualFeasible dual)
    {x : Point} (hx : x ∈ P.feasibleSet) :
    P.dualObjective hG dual ≤ P.objective x := by
  letI : Invertible P.G := hG.isUnit.invertible
  rcases (P.mem_feasibleSet_iff x).1 hx with ⟨hEq, hIneq⟩
  let x0 : Point := WithLp.toLp 2 ((⅟ P.G).mulVec dual.y)
  have hy0 : dual.y = P.G.mulVec x0 := by
    -- Use the right-inverse identity once to put the center into owner-normal form.
    dsimp [x0]
    symm
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.mulVec dual.y) (mul_invOf_self P.G)
  have hPenaltyNonneg :
      0 ≤ dotProduct dual.ineqMultiplier (P.Aineq.mulVec x - P.bineq) := by
    -- Dual-feasible multipliers and feasible inequality residuals make every summand nonnegative.
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hdual.nonneg i) (sub_nonneg.mpr (hIneq i))
  have hEnergyNonneg :
      0 ≤ (1 / 2 : ℝ) * dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
    -- Positive definiteness implies the centered quadratic energy is nonnegative.
    have hcore :
        0 ≤ dotProduct (x - x0) (P.G.mulVec (x - x0)) := by
      simpa using hG.posSemidef.dotProduct_mulVec_nonneg (x - x0)
    nlinarith
  have hgap :=
    P.objective_sub_dualObjective_eq_ineqPenalty_add_energy
      hG hdual.stationarity hEq hy0
  -- The gap identity is now exactly the sum of two nonnegative quantities.
  linarith

/-- Helper for Chapter09 Theorem 9.2.1: perturbing one inequality multiplier and shifting `y`
by the matching inequality row preserves the Chapter 9 stationarity equation. -/
lemma satisfiesDualStationarity_perturbIneq
    (P : QuadraticProgram n me mi) {dual : DualVariable P}
    (hstation : P.SatisfiesDualStationarity dual)
    (i : Fin mi) (t : ℝ) :
    let dual' : DualVariable P :=
      { eqMultiplier := dual.eqMultiplier
        ineqMultiplier := WithLp.toLp 2
          (Function.update dual.ineqMultiplier.ofLp i (dual.ineqMultiplier i + t))
        y := dual.y + t • WithLp.toLp 2 (P.Aineq i) }
    P.SatisfiesDualStationarity dual' := by
  let e : Fin mi → ℝ := Pi.single i (1 : ℝ)
  have hupdate :
      Function.update dual.ineqMultiplier.ofLp i (dual.ineqMultiplier i + t) =
        dual.ineqMultiplier.ofLp + t • e := by
    -- Updating one coordinate is the same as adding a scaled basis vector.
    ext j
    by_cases hji : j = i
    · subst hji
      simp [e, Function.update]
    · simp [e, Function.update, hji]
  have hrow : P.Aineqᵀ *ᵥ e = P.Aineq i := by
    -- Multiplying the transpose by the basis vector extracts the `i`-th row.
    ext k
    simp [e, Matrix.mulVec]
  -- Route correction: keep the perturbation on the owner-level stationarity equation instead of
  -- reopening the Euclidean transport.
  dsimp [QuadraticProgram.SatisfiesDualStationarity] at hstation ⊢
  calc
    P.Aeqᵀ *ᵥ dual.eqMultiplier.ofLp +
        P.Aineqᵀ *ᵥ Function.update dual.ineqMultiplier.ofLp i (dual.ineqMultiplier i + t)
        = (P.Aeqᵀ *ᵥ dual.eqMultiplier.ofLp + P.Aineqᵀ *ᵥ dual.ineqMultiplier.ofLp) +
            t • (P.Aineqᵀ *ᵥ e) := by
              rw [hupdate, Matrix.mulVec_add, Matrix.mulVec_smul]
              simpa [add_assoc, add_left_comm, add_comm]
    _ = dual.y.ofLp + P.g.ofLp + t • (P.Aineqᵀ *ᵥ e) := by
          rw [hstation]
    _ = dual.y.ofLp + t • P.Aineq i + P.g.ofLp := by
          rw [hrow]
          simpa [add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter09 Theorem 9.2.1: updating one inequality multiplier coordinate adds the
expected scalar correction to any dot-product pairing. -/
lemma dotProduct_update_eq_add
    (u r : IneqMultiplier) (i : Fin mi) (t : ℝ) :
    dotProduct (WithLp.toLp 2 (Function.update u.ofLp i (u i + t))) r =
      dotProduct u r + t * r i := by
  let e : Fin mi → ℝ := Pi.single i (1 : ℝ)
  have hupdate :
      Function.update u.ofLp i (u i + t) = u.ofLp + t • e := by
    -- Updating one coordinate is the same as adding a scaled basis vector.
    ext j
    by_cases hji : j = i
    · subst hji
      simp [e, Function.update]
    · simp [e, Function.update, hji]
  -- Move back to the underlying function model, expand the linear pairing, and evaluate the
  -- basis-vector contribution.
  change dotProduct (Function.update u.ofLp i (u i + t)) r.ofLp =
      dotProduct u.ofLp r.ofLp + t * r.ofLp i
  rw [hupdate, add_dotProduct, smul_dotProduct, single_one_dotProduct]
  ring

/-- Helper for Chapter09 Theorem 9.2.1: shifting `y` by a multiple of one inequality row changes
the inverse-Hessian quadratic energy by the exact quadratic Taylor expansion around `xStar`. -/
lemma invQuadratic_shift_eq
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {xStar y : Point} (hy : y = P.G.mulVec xStar) (row : Point) (t : ℝ) :
    dotProduct (y + t • row) ((P.G⁻¹).mulVec (y + t • row)) =
      dotProduct y ((P.G⁻¹).mulVec y) + 2 * t * dotProduct row xStar +
        t ^ 2 * dotProduct row ((P.G⁻¹).mulVec row) := by
  letI : Invertible P.G := hG.isUnit.invertible
  have hyInvOf : (⅟ P.G).mulVec y = xStar := by
    -- Apply the inverse identity once to rewrite `G⁻¹ y` back to the primal point `xStar`.
    rw [hy]
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.mulVec xStar) (invOf_mul_self P.G)
  have hyInv : (P.G⁻¹).mulVec y = xStar := by
    simpa [Matrix.invOf_eq_nonsing_inv] using hyInvOf
  have hInvSymm : (P.G⁻¹).IsSymm := P.hG_symm.inv
  have hInvTranspose : (P.G⁻¹).transpose = P.G⁻¹ := by
    simpa [Matrix.IsSymm] using hInvSymm
  have hleftMixed :
      dotProduct y ((P.G⁻¹).mulVec row) = dotProduct row xStar := by
    -- Move the inverse matrix across the pairing and then rewrite `G⁻¹ y`.
    calc
      dotProduct y ((P.G⁻¹).mulVec row) = dotProduct ((P.G⁻¹).transpose.mulVec y) row := by
        simpa using dotProduct_mulVec_eq_transpose_mulVec (A := P.G⁻¹) y row
      _ = dotProduct ((P.G⁻¹).mulVec y) row := by
        rw [hInvTranspose]
      _ = dotProduct xStar row := by rw [hyInv]
      _ = dotProduct row xStar := by rw [dotProduct_comm]
  have hrightMixed :
      dotProduct row ((P.G⁻¹).mulVec y) = dotProduct row xStar := by
    -- The second mixed term uses the same inverse rewrite without any further transport.
    rw [hyInv]
  -- Route correction: expand the shifted quadratic form exactly once after the two mixed-term
  -- normal forms are in place.
  change dotProduct (y.ofLp + t • row.ofLp) (P.G⁻¹ *ᵥ (y.ofLp + t • row.ofLp)) =
      dotProduct y.ofLp (P.G⁻¹ *ᵥ y.ofLp) + 2 * t * dotProduct row.ofLp xStar.ofLp +
        t ^ 2 * dotProduct row.ofLp (P.G⁻¹ *ᵥ row.ofLp)
  calc
    dotProduct (y.ofLp + t • row.ofLp) (P.G⁻¹ *ᵥ (y.ofLp + t • row.ofLp))
        = dotProduct (y.ofLp + t • row.ofLp) (P.G⁻¹ *ᵥ y.ofLp) +
            dotProduct (y.ofLp + t • row.ofLp) (t • (P.G⁻¹ *ᵥ row.ofLp)) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add]
    _ = (dotProduct y.ofLp (P.G⁻¹ *ᵥ y.ofLp) + dotProduct (t • row.ofLp) (P.G⁻¹ *ᵥ y.ofLp)) +
          (dotProduct y.ofLp (t • (P.G⁻¹ *ᵥ row.ofLp)) +
            dotProduct (t • row.ofLp) (t • (P.G⁻¹ *ᵥ row.ofLp))) := by
              rw [add_dotProduct, add_dotProduct]
    _ = (dotProduct y.ofLp (P.G⁻¹ *ᵥ y.ofLp) + t * dotProduct row.ofLp xStar.ofLp) +
          (t * dotProduct row.ofLp xStar.ofLp +
            (t * (dotProduct row.ofLp (P.G⁻¹ *ᵥ row.ofLp) * t))) := by
              rw [smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
                hleftMixed, hrightMixed]
              ring_nf
    _ = dotProduct y.ofLp (P.G⁻¹ *ᵥ y.ofLp) + 2 * t * dotProduct row.ofLp xStar.ofLp +
          t ^ 2 * dotProduct row.ofLp (P.G⁻¹ *ᵥ row.ofLp) := by
            simp [pow_two]
            ring

/-- Helper for Chapter09 Theorem 9.2.1: perturbing one inequality multiplier and the matching
auxiliary-vector coordinate changes the Chapter 9 dual objective by the exact scalar quadratic
formula used in the reverse implication. -/
lemma dualObjective_perturbIneq_eq
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {xStar : Point} {dualStar : DualVariable P}
    (hy : dualStar.y = P.G.mulVec xStar)
    (i : Fin mi) (t : ℝ) :
    let dual' : DualVariable P :=
      { eqMultiplier := dualStar.eqMultiplier
        ineqMultiplier := WithLp.toLp 2
          (Function.update dualStar.ineqMultiplier.ofLp i (dualStar.ineqMultiplier i + t))
        y := dualStar.y + t • WithLp.toLp 2 (P.Aineq i) }
    P.dualObjective hG dual' =
      P.dualObjective hG dualStar -
        t * ((P.Aineq.mulVec xStar) i - P.bineq i) -
        (1 / 2 : ℝ) * t ^ 2 *
          dotProduct (WithLp.toLp 2 (P.Aineq i))
            ((P.G⁻¹).mulVec (WithLp.toLp 2 (P.Aineq i))) := by
  letI : Invertible P.G := hG.isUnit.invertible
  let row : Point := WithLp.toLp 2 (P.Aineq i)
  let dual' : DualVariable P :=
    { eqMultiplier := dualStar.eqMultiplier
      ineqMultiplier := WithLp.toLp 2
        (Function.update dualStar.ineqMultiplier.ofLp i (dualStar.ineqMultiplier i + t))
      y := dualStar.y + t • row }
  have hupdateBineq :
      dotProduct dual'.ineqMultiplier P.bineq =
        dotProduct dualStar.ineqMultiplier P.bineq + t * P.bineq i := by
    -- The perturbed inequality multiplier only changes the `i`-th dual pairing by `t * b_i`.
    dsimp [dual', row]
    simpa using dotProduct_update_eq_add dualStar.ineqMultiplier P.bineq i t
  have hupdateBineq' :
      dotProduct P.bineq dual'.ineqMultiplier =
        dotProduct P.bineq dualStar.ineqMultiplier + t * P.bineq i := by
    -- Commute the pairing so the update lemma applies on the multiplier side.
    rw [dotProduct_comm, hupdateBineq, dotProduct_comm]
  have hquadShift :
      dotProduct dual'.y ((⅟ P.G).mulVec dual'.y) =
        dotProduct dualStar.y ((⅟ P.G).mulVec dualStar.y) +
          2 * t * dotProduct row xStar +
          t ^ 2 * dotProduct row ((⅟ P.G).mulVec row) := by
    -- Reuse the inverse-Hessian shift identity in the `invOf` spelling expected by
    -- `dualObjective`.
    dsimp [dual', row]
    simpa [Matrix.invOf_eq_nonsing_inv] using
      P.invQuadratic_shift_eq hG (xStar := xStar) (y := dualStar.y) hy
        (WithLp.toLp 2 (P.Aineq i)) t
  have hrowEval : dotProduct row xStar = (P.Aineq.mulVec xStar) i := by
    -- The `i`-th inequality row paired with `xStar` is exactly the `i`-th matrix product entry.
    rfl
  -- Route correction: expand the dual objective exactly once, then insert the two owner-level
  -- perturbation rewrites before finishing the scalar algebra.
  calc
    P.dualObjective hG dual' =
        dotProduct P.beq dualStar.eqMultiplier + dotProduct P.bineq dual'.ineqMultiplier -
          (1 / 2 : ℝ) * dotProduct dual'.y ((⅟ P.G).mulVec dual'.y) := by
            rw [QuadraticProgram.dualObjective]
    _ = dotProduct P.beq dualStar.eqMultiplier +
          (dotProduct P.bineq dualStar.ineqMultiplier + t * P.bineq i) -
          (1 / 2 : ℝ) *
            (dotProduct dualStar.y ((⅟ P.G).mulVec dualStar.y) +
              2 * t * dotProduct row xStar +
              t ^ 2 * dotProduct row ((⅟ P.G).mulVec row)) := by
                rw [hupdateBineq', hquadShift]
    _ = P.dualObjective hG dualStar -
          t * ((P.Aineq.mulVec xStar) i - P.bineq i) -
          (1 / 2 : ℝ) * t ^ 2 * dotProduct row ((P.G⁻¹).mulVec row) := by
            rw [QuadraticProgram.dualObjective, hrowEval, Matrix.invOf_eq_nonsing_inv]
            ring

/-- Helper for Chapter09 Theorem 9.2.1: dual optimality, primal feasibility, and the compatibility
`y = G xStar` force complementary slackness on every inequality coordinate. -/
lemma complementarySlackness_of_isDualSolution_of_feasible_of_y_eq_mulVec
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {xStar : Point} (hxStar : xStar ∈ P.feasibleSet)
    {dualStar : DualVariable P} (hy : dualStar.y = P.G.mulVec xStar)
    (hdual : P.IsDualSolution hG dualStar) :
    ∀ i : Fin mi, dualStar.ineqMultiplier i * ((P.Aineq.mulVec xStar) i - P.bineq i) = 0 := by
  letI : Invertible P.G := hG.isUnit.invertible
  intro i
  let residual : ℝ := (P.Aineq.mulVec xStar) i - P.bineq i
  have hResidualNonneg : 0 ≤ residual := by
    -- Feasibility makes the `i`-th inequality residual nonnegative.
    rcases (P.mem_feasibleSet_iff xStar).1 hxStar with ⟨_, hIneq⟩
    exact sub_nonneg.mpr (hIneq i)
  by_cases hlam : dualStar.ineqMultiplier i = 0
  · -- If the multiplier is already zero, complementary slackness is immediate.
    simp [residual, hlam]
  by_cases hResidualZero : residual = 0
  · -- If the inequality is active with zero residual, the product is also immediate.
    simp [residual, hResidualZero]
  have hLamPos : 0 < dualStar.ineqMultiplier i := by
    have hneq : (0 : ℝ) ≠ dualStar.ineqMultiplier i := by
      exact mt Eq.symm hlam
    exact lt_of_le_of_ne (hdual.1.nonneg i) hneq
  have hResidualPos : 0 < residual := by
    have hneq : (0 : ℝ) ≠ residual := by
      exact mt Eq.symm hResidualZero
    exact lt_of_le_of_ne hResidualNonneg hneq
  let row : Point := WithLp.toLp 2 (P.Aineq i)
  let d : ℝ := dotProduct row ((⅟ P.G).mulVec row)
  have hdNonneg : 0 ≤ d := by
    -- The inverse of a positive-definite matrix is positive definite as well.
    have hInvPosDef : (⅟ P.G).PosDef := by
      simpa using hG.inv
    simpa [d, row] using hInvPosDef.posSemidef.dotProduct_mulVec_nonneg row
  let δ : ℝ := min (dualStar.ineqMultiplier i / 2) (residual / (d + 1))
  have hδPos : 0 < δ := by
    -- Choose a strictly positive perturbation that stays feasible and small enough.
    apply lt_min
    · linarith
    · have hd1Pos : 0 < d + 1 := by linarith
      exact div_pos hResidualPos hd1Pos
  let dual' : DualVariable P :=
    { eqMultiplier := dualStar.eqMultiplier
      ineqMultiplier := WithLp.toLp 2
        (Function.update dualStar.ineqMultiplier.ofLp i
          (dualStar.ineqMultiplier i - δ))
      y := dualStar.y - δ • row }
  have hStationary' : P.SatisfiesDualStationarity dual' := by
    -- The matched perturbation keeps the Chapter 9 stationarity equation unchanged.
    simpa [dual', row, sub_eq_add_neg] using
      P.satisfiesDualStationarity_perturbIneq hdual.1.stationarity i (-δ)
  have hUpdateNonneg : 0 ≤ dualStar.ineqMultiplier i - δ := by
    -- The chosen perturbation never drives the updated multiplier negative.
    have hδLeHalf : δ ≤ dualStar.ineqMultiplier i / 2 := min_le_left _ _
    linarith
  have hDualFeasible' : P.IsDualFeasible dual' := by
    refine ⟨hStationary', ?_⟩
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [dual', Function.update] using hUpdateNonneg
    · simpa [dual', Function.update, hji] using hdual.1.nonneg j
  have hOptimal :=
    (P.isDualSolution_iff hG dualStar).1 hdual |>.2 dual' hDualFeasible'
  have hδBound :
      δ * (d + 1) ≤ residual := by
    -- The second branch in the definition of `δ` controls the quadratic remainder.
    exact (le_div_iff₀ (by linarith : 0 < d + 1)).mp (min_le_right _ _)
  have hδdLtResidual : δ * d < residual := by
    -- Dropping the extra positive `δ` term leaves a strict bound on `δ * d`.
    have hlt : δ * d < δ * (d + 1) := by
      nlinarith
    exact lt_of_lt_of_le hlt hδBound
  have hPositiveGain :
      0 < δ * residual - (1 / 2 : ℝ) * δ ^ 2 * d := by
    -- The negative perturbation raises the dual objective if the residual were positive.
    have hInner : 0 < residual - (1 / 2 : ℝ) * δ * d := by
      linarith
    nlinarith [hδPos, hInner]
  have hPerturb :
      P.dualObjective hG dual' =
        P.dualObjective hG dualStar +
          (δ * residual - (1 / 2 : ℝ) * δ ^ 2 * d) := by
    -- Specialize the exact perturbation identity at `t = -δ`.
    simpa [dual', row, d, residual, δ, sub_eq_add_neg, pow_two, mul_assoc, mul_left_comm,
      mul_comm, add_assoc, add_left_comm, add_comm] using
      P.dualObjective_perturbIneq_eq hG hy i (-δ)
  -- The explicit perturbation contradicts maximality unless the complementary-slackness product
  -- vanishes.
  rw [hPerturb] at hOptimal
  linarith

/-- Chapter09 Theorem 9.2.1: let `P` encode primal problem `(9.1.1)`-`(9.1.3)` with
positive-definite Hessian `P.G`. For a feasible point `xStar ∈ X = P.feasibleSet`, `xStar`
solves the primal problem if and only if there exists a dual solution of `(9.2.8)`-`(9.2.10)`
whose auxiliary vector satisfies `y* = G xStar`. -/
theorem primalSolution_iff_dualSolution
    (P : QuadraticProgram n me mi)
    (hG : P.G.PosDef)
    {xStar : Point}
    (hxStar : xStar ∈ P.feasibleSet) :
    IsMinOn P.objective P.feasibleSet xStar ↔
      ∃ dualStar : DualVariable P,
        dualStar.y = P.G.mulVec xStar ∧ P.IsDualSolution hG dualStar := by
  constructor
  · intro hMin
    have hLocalMin : IsLocalMinOn P.objective P.feasibleSet xStar := hMin.localize
    rcases
        P.exists_isKKTPoint_with_secondOrderNecessaryCondition xStar hxStar hLocalMin with
      ⟨lamStar, hKKT, _⟩
    let dualStar : DualVariable P :=
      { eqMultiplier := WithLp.toLp 2 (fun i ↦ lamStar (Fin.castAdd mi i))
        ineqMultiplier := WithLp.toLp 2 (fun i ↦ lamStar (Fin.natAdd me i))
        y := WithLp.toLp 2 (P.G.mulVec xStar) }
    have hy : dualStar.y = P.G.mulVec xStar := by
      simp [dualStar]
    have hMultiplier :
        multiplierVector dualStar.multiplier = lamStar := by
      -- The packaged split multiplier is exactly the original Chapter 8 multiplier vector.
      funext j
      rcases h : finSumFinEquiv.symm j with k | k
      · have hj : j = Fin.castAdd mi k := by
          simpa using congrArg finSumFinEquiv h
        subst hj
        simp [dualStar, QuadraticProgram.multiplierVector]
      · have hj : j = Fin.natAdd me k := by
          simpa using congrArg finSumFinEquiv h
        subst hj
        simp [dualStar, QuadraticProgram.multiplierVector]
    have hDualFeasible : P.IsDualFeasible dualStar := by
      constructor
      · -- Route correction: convert the Chapter 8 Euclidean KKT stationarity clause to the
        -- Chapter 9 matrix equation exactly once at the packaged dual variable.
        have hStationary :
            ∇ (P.toConstrainedOptimizationProblem.euclideanLagrangian
                (multiplierVector dualStar.multiplier))
                (WithLp.toLp 2 (pointEquiv xStar)) = 0 := by
          simpa [hMultiplier] using hKKT.stationarity
        simpa [QuadraticProgram.SatisfiesDualStationarity, dualStar, DualVariable.multiplier, hy]
          using
          (P.euclideanLagrangianStationarity_iff_matrixStationarity xStar dualStar.multiplier).1
            hStationary
      · -- The KKT nonnegativity on the inequality block is exactly Chapter 9 dual feasibility.
        intro i
        exact hKKT.dualFeasible (Fin.natAdd me i)
          (by
            simp [ConstrainedOptimizationProblem.ineqIndices,
              StandardConstrainedOptimizationProblem.ineqIndices,
              QuadraticProgram.toConstrainedOptimizationProblem,
              QuadraticProgram.toStandardConstrainedOptimizationProblem])
    have hCompl :
        ∀ i : Fin mi,
          dualStar.ineqMultiplier i * ((P.Aineq.mulVec xStar) i - P.bineq i) = 0 := by
      intro i
      -- The inequality block of Chapter 8 complementary slackness is already the Chapter 9 one.
      have hcs :=
        hKKT.complementarySlackness (Fin.natAdd me i)
          (by
            simp [ConstrainedOptimizationProblem.ineqIndices,
              StandardConstrainedOptimizationProblem.ineqIndices,
              QuadraticProgram.toStandardConstrainedOptimizationProblem])
      have hconstraint :
          P.toConstrainedOptimizationProblem.constraint (Fin.natAdd me i) (pointEquiv xStar) =
            (P.Aineq.mulVec xStar) i - P.bineq i := by
        calc
          P.toConstrainedOptimizationProblem.constraint (Fin.natAdd me i) (pointEquiv xStar)
              = P.standardConstraint (Fin.natAdd me i)
                  (((EuclideanSpace.equiv (Fin n) ℝ).symm) (pointEquiv xStar)) := by
                    rfl
          _ = P.standardConstraint (Fin.natAdd me i) xStar := by
                exact congrArg (P.standardConstraint (Fin.natAdd me i)) (WithLp.ofLp_toLp 2 xStar)
          _ = (P.Aineq.mulVec xStar) i - P.bineq i := P.standardConstraint_natAdd_eq i xStar
      rw [hconstraint] at hcs
      show lamStar (Fin.natAdd me i) * ((P.Aineq.mulVec xStar) i - P.bineq i) = 0
      exact hcs
    have hValue :
        P.objective xStar = P.dualObjective hG dualStar := by
      -- Feasibility, complementary slackness, and the compatibility `y = G xStar` close the
      -- primal-dual value identity at the constructed witness.
      calc
        P.objective xStar = ℒ[P] xStar dualStar.multiplier := by
          symm
          exact
            P.lagrangian_eq_objective_of_feasible_of_complementarySlackness
              hxStar hCompl
        _ = P.dualObjective hG dualStar := by
          symm
          exact
            P.dualObjective_eq_lagrangian_of_y_eq_mulVec
              hG hDualFeasible.stationarity hy
    have hDualSolution : P.IsDualSolution hG dualStar := by
      rw [P.isDualSolution_iff]
      refine ⟨hDualFeasible, ?_⟩
      intro dual' hdual'
      -- The source comparison chain is weak duality at `xStar` followed by the attained-value
      -- identity for the KKT-packaged witness.
      calc
        P.dualObjective hG dual' ≤ P.objective xStar := by
          exact
            P.dualObjective_le_objective_of_isDualFeasible_of_feasible
              hG hdual' hxStar
        _ = P.dualObjective hG dualStar := hValue
    exact ⟨dualStar, hy, hDualSolution⟩
  · rintro ⟨dualStar, hy, hDualSolution⟩
    have hCompl :
        ∀ i : Fin mi,
          dualStar.ineqMultiplier i * ((P.Aineq.mulVec xStar) i - P.bineq i) = 0 :=
      P.complementarySlackness_of_isDualSolution_of_feasible_of_y_eq_mulVec
        hG hxStar hy hDualSolution
    have hValue :
        P.objective xStar = P.dualObjective hG dualStar := by
      -- Recover the primal-dual value identity from the now-established complementary slackness.
      calc
        P.objective xStar = ℒ[P] xStar dualStar.multiplier := by
          symm
          exact
            P.lagrangian_eq_objective_of_feasible_of_complementarySlackness
              hxStar hCompl
        _ = P.dualObjective hG dualStar := by
          symm
          exact
            P.dualObjective_eq_lagrangian_of_y_eq_mulVec
              hG hDualSolution.1.stationarity hy
    rw [isMinOn_iff]
    intro x hx
    -- Once the dual optimum attains the primal value at `xStar`, weak duality against any
    -- feasible `x` gives the primal optimality inequality immediately.
    calc
      P.objective xStar = P.dualObjective hG dualStar := hValue
      _ ≤ P.objective x := by
        exact
          P.dualObjective_le_objective_of_isDualFeasible_of_feasible
            hG hDualSolution.1 hx

end QuadraticProgram
