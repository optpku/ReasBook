/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Regularity

open Filter

noncomputable section

section Chapter12Theorem1223

variable {n m : ℕ}

-- Domain sampling:
-- * primary domain: Wilson-Han-Powell SQP accumulation-point theory and KKT multipliers for a
--   fixed equality-constrained problem
-- * inspected owner abstractions:
--   `EqualityConstrainedProblem`, `EqualityConstrainedProblem.IsKKTPoint`,
--   `EqualityConstrainedProblem.toStandardPenaltyProblem`,
--   `LagrangeNewtonMethod.IsFor` in `Theorem_12_1_2`,
--   `SmoothExactPenaltyMethodFor` in `Theorem_12_7_3`, and
--   `WilsonHanPowellMethod`, `WilsonHanPowellMethod.toStandardPenaltyProblem`,
--   `WilsonHanPowellMethod.approximatePenaltyStepAt`, and
--   `WilsonHanPowellMethod.subproblemAt` in `Algorithm_12_2_2`,
--   together with `StandardPenaltyProblem.IsLagrangeMultiplier` in `Theorem_10_6_1`
-- * source/core/bridge triage:
--   - source-facing layer here: a Wilson-Han-Powell run specialized to a fixed
--     equality-constrained problem;
--   - core/canonical owner for the problem data: `EqualityConstrainedProblem`;
--   - bridge/view layer here: the theorem-local compatibility predicate
--     `method.IsFor problem`, together with the equality-only Chapter 10 bridge
--     `problem.toStandardPenaltyProblem` used only for the Lagrange-multiplier conclusion
-- * primitive data vs. derived API:
--   - primitive owner data are the fixed `EqualityConstrainedProblem` and the underlying
--     `WilsonHanPowellMethod`;
--   - the specialization equalities `objectiveFunction = problem.objective` and
--     `constraintFunction = problem.constraintVector` are theorem-local bridge data relating
--     the canonical method owner to the fixed problem owner;
--   - the mixed-constraint `StandardPenaltyProblem` surface is derived only as the equality-only
--     bridge used by the conclusion

namespace WilsonHanPowellMethod

/-- The source condition `(12.2.16)` for a Wilson-Han-Powell run: there are constants
`mLower, MUpper > 0` such that `mLower * ‖d‖^2 ≤ dᵀ B_k d ≤ MUpper * ‖d‖^2` for every stage `k`
and every direction `d`. -/
def SatisfiesQuadraticHessianBounds (method : WilsonHanPowellMethod n m) : Prop :=
  ∃ mLower MUpper : ℝ,
    0 < mLower ∧
    0 < MUpper ∧
      ∀ k : ℕ, ∀ d : WilsonHanPowellPoint n,
        mLower * ‖d‖ ^ (2 : ℕ) ≤
            dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ∧
          dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ≤
            MUpper * ‖d‖ ^ (2 : ℕ)

/-- Unfolding `method.SatisfiesQuadraticHessianBounds` gives the exact source hypothesis
`(12.2.16)` without extra symmetry or active-stage restrictions. -/
theorem satisfiesQuadraticHessianBounds_iff
    (method : WilsonHanPowellMethod n m) :
    method.SatisfiesQuadraticHessianBounds ↔
      ∃ mLower MUpper : ℝ,
        0 < mLower ∧
        0 < MUpper ∧
          ∀ k : ℕ, ∀ d : WilsonHanPowellPoint n,
            mLower * ‖d‖ ^ (2 : ℕ) ≤
                dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ∧
              dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ≤
                MUpper * ‖d‖ ^ (2 : ℕ) :=
  Iff.rfl

/-- The source multiplier bound in Theorem 12.2.3: the explicit sequence `lam` satisfies
`‖lam k‖∞ ≤ σ` for every stage `k`. -/
def IsUniformlyBoundedMultiplierSequence
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m) : Prop :=
  ∀ k : ℕ, ‖lam k‖∞ ≤ method.sigma

/-- Unfolding `method.IsUniformlyBoundedMultiplierSequence lam` gives the source hypothesis
`‖λ_k‖∞ ≤ σ` for all `k`. -/
theorem isUniformlyBoundedMultiplierSequence_iff
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m) :
    method.IsUniformlyBoundedMultiplierSequence lam ↔
      ∀ k : ℕ, ‖lam k‖∞ ≤ method.sigma :=
  Iff.rfl

/-- A Wilson-Han-Powell run has theorem-local active-stage positive lower and upper quadratic
Hessian bounds when every active Hessian approximation is symmetric and there are constants
`mLower, MUpper > 0` with `mLower * ‖d‖^2 ≤ dᵀ B_k d ≤ MUpper * ‖d‖^2` for every active stage
`k ≥ 1` and direction `d`. -/
def HasUniformHessianBounds (method : WilsonHanPowellMethod n m) : Prop :=
  ∃ mLower MUpper : ℝ,
    0 < mLower ∧
    0 < MUpper ∧
      (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        (method.hessianApproximation k).IsSymm) ∧
      (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ d : WilsonHanPowellPoint n,
        mLower * ‖d‖ ^ (2 : ℕ) ≤
          dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))) ∧
      (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ d : WilsonHanPowellPoint n,
        dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ≤
          MUpper * ‖d‖ ^ (2 : ℕ))

/-- Unfolding `method.HasUniformHessianBounds` gives the theorem-local active-stage Hessian
helper condition: active-stage symmetry together with existential quadratic-form bounds for the
Hessian approximations `B_k` along the active stages `k ≥ 1`. -/
theorem hasUniformHessianBounds_iff
    (method : WilsonHanPowellMethod n m) :
    method.HasUniformHessianBounds ↔
      ∃ mLower MUpper : ℝ,
        0 < mLower ∧
        0 < MUpper ∧
          (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
            (method.hessianApproximation k).IsSymm) ∧
          (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ d : WilsonHanPowellPoint n,
            mLower * ‖d‖ ^ (2 : ℕ) ≤
              dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp))) ∧
          (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ d : WilsonHanPowellPoint n,
              dotProduct d (WithLp.toLp 2 ((method.hessianApproximation k).mulVec d.ofLp)) ≤
              MUpper * ‖d‖ ^ (2 : ℕ)) :=
  Iff.rfl

/-- A Wilson-Han-Powell run has theorem-local bounded search multipliers when every active
stage subproblem admits an equality multiplier `λ_k` for the recorded search direction `d_k`
whose equality-only KKT system is satisfied and whose sup norm is bounded by the penalty
parameter `σ`. This matches the multipliers used in the source stationarity identity
`g_k + B_k d_k = A(x_k) λ_k`, not the separate Step-4 update sequence
`method.multiplier (k + 1)`. -/
def HasBoundedSearchMultipliers (method : WilsonHanPowellMethod n m) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
    ∃ lam : WilsonHanPowellMultiplier m,
      ‖lam‖∞ ≤ method.sigma ∧
        WilsonHanPowellSubproblem.SatisfiesKKT (method.subproblemAt k)
          (method.direction k).ofLp
          lam.ofLp
          0

/-- Unfolding `method.HasBoundedSearchMultipliers` gives the source stagewise bounded KKT-search
multiplier condition for the active Wilson-Han-Powell subproblems. -/
theorem hasBoundedSearchMultipliers_iff
    (method : WilsonHanPowellMethod n m) :
    method.HasBoundedSearchMultipliers ↔
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        ∃ lam : WilsonHanPowellMultiplier m,
          ‖lam‖∞ ≤ method.sigma ∧
            WilsonHanPowellSubproblem.SatisfiesKKT (method.subproblemAt k)
              (method.direction k).ofLp
              lam.ofLp
              0 :=
  Iff.rfl

/-- A theorem-local explicit sequence `lam` is a bounded Wilson-Han-Powell search-multiplier
sequence
when, at every active stage `k ≥ 1`, `lam k` satisfies the equality-only KKT system for the
recorded search direction `d_k` and also obeys the source bound `‖lam k‖∞ ≤ σ`. This keeps the
textbook sequence `λ_k` explicit instead of packaging it only as stagewise witness existence. -/
def IsBoundedSearchMultiplierSequence
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
    ‖lam k‖∞ ≤ method.sigma ∧
      WilsonHanPowellSubproblem.SatisfiesKKT (method.subproblemAt k)
        (method.direction k).ofLp
        (lam k).ofLp
        0

/-- Unfolding `method.IsBoundedSearchMultiplierSequence lam` gives the explicit stagewise
multiplier-sequence version of the source hypothesis `‖λ_k‖∞ ≤ σ`. -/
theorem isBoundedSearchMultiplierSequence_iff
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m) :
    method.IsBoundedSearchMultiplierSequence lam ↔
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        ‖lam k‖∞ ≤ method.sigma ∧
          WilsonHanPowellSubproblem.SatisfiesKKT (method.subproblemAt k)
            (method.direction k).ofLp
            (lam k).ofLp
            0 :=
  Iff.rfl

/-- An explicit bounded source multiplier sequence gives the existential active-stage search
multiplier package used by theorem-local helper API. -/
theorem IsBoundedSearchMultiplierSequence.hasBoundedSearchMultipliers
    {method : WilsonHanPowellMethod n m}
    {lam : ℕ → WilsonHanPowellMultiplier m}
    (hLam : method.IsBoundedSearchMultiplierSequence lam) :
    method.HasBoundedSearchMultipliers := by
  intro k hk hcont
  exact ⟨lam k, hLam k hk hcont⟩

/-- `method.IsFor problem` is the theorem-local bridge saying that the canonical
Algorithm 12.2.2 owner `method` is being run for the fixed equality-constrained problem
`problem`: its recorded objective and constraint maps are exactly the canonical Chapter 12
owners `problem.objective` and `problem.constraintVector`. -/
def IsFor
    (method : WilsonHanPowellMethod n m)
    (problem : EqualityConstrainedProblem n m) : Prop :=
  method.objectiveFunction = problem.objective ∧
    method.constraintFunction = problem.constraintVector

/-- Under `method.IsFor problem`, the recorded Wilson-Han-Powell objective is the fixed
objective `problem.objective`. -/
theorem IsFor.objectiveFunction_eq
    {method : WilsonHanPowellMethod n m} {problem : EqualityConstrainedProblem n m}
    (h : method.IsFor problem) :
    method.objectiveFunction = problem.objective :=
  h.1

/-- Under `method.IsFor problem`, the recorded Wilson-Han-Powell constraint map is the fixed
constraint vector `problem.constraintVector`. -/
theorem IsFor.constraintFunction_eq
    {method : WilsonHanPowellMethod n m} {problem : EqualityConstrainedProblem n m}
    (h : method.IsFor problem) :
    method.constraintFunction = problem.constraintVector :=
  h.2

/-- Under `method.IsFor problem`, the equality-only Chapter 10 owner recorded by `method`
agrees with the canonical equality-only bridge of `problem`. -/
theorem IsFor.toStandardPenaltyProblem_eq
    {method : WilsonHanPowellMethod n m} {problem : EqualityConstrainedProblem n m}
    (h : method.IsFor problem) :
    method.toStandardPenaltyProblem = problem.toStandardPenaltyProblem := by
  rcases h with ⟨hObjective, hConstraint⟩
  have hConstraint' :
      (fun i x ↦ method.constraintFunction x i) = problem.constraint := by
    funext i x
    simpa [EqualityConstrainedProblem.constraintVector] using
      congrArg (fun v : WilsonHanPowellMultiplier m ↦ v i) (congrFun hConstraint x)
  have hPenaltyProblem :
      wilsonHanPowellPenaltyProblem method.objectiveFunction method.constraintFunction =
        problem.toStandardPenaltyProblem := by
    change
      StandardPenaltyProblem.mk
          m
          le_rfl
          method.objectiveFunction
          (fun i x ↦ method.constraintFunction x i) =
        StandardPenaltyProblem.mk
          m
          le_rfl
          problem.objective
          problem.constraint
    congr
  simpa [WilsonHanPowellMethod.toStandardPenaltyProblem] using hPenaltyProblem

/-- The theorem-local bridge `method.IsFor problem` is equivalent to saying that the
equality-only Chapter 10 owner recorded by `method` matches the canonical bridge of `problem`. -/
theorem isFor_iff_toStandardPenaltyProblem_eq
    (method : WilsonHanPowellMethod n m)
    (problem : EqualityConstrainedProblem n m) :
    method.IsFor problem ↔
      method.toStandardPenaltyProblem = problem.toStandardPenaltyProblem := by
  constructor
  · exact fun h ↦ h.toStandardPenaltyProblem_eq
  · intro h
    refine ⟨?_, ?_⟩
    · simpa
        [ WilsonHanPowellMethod.toStandardPenaltyProblem
        , EqualityConstrainedProblem.toStandardPenaltyProblem
        , wilsonHanPowellPenaltyProblem
        ]
      using congrArg StandardPenaltyProblem.objective h
    · funext x
      ext i
      simpa
        [ WilsonHanPowellMethod.toStandardPenaltyProblem
        , EqualityConstrainedProblem.toStandardPenaltyProblem
        , EqualityConstrainedProblem.constraintVector
        , wilsonHanPowellPenaltyProblem
        ]
      using congrFun (congrFun (congrArg StandardPenaltyProblem.constraint h) i) x

/-- A point `xStar` is an accumulation point of the genuine Wilson-Han-Powell iterates recorded
by `method` when some strictly monotone subsequence of the source iterates `x_(φ k + 1)`
converges to `xStar` and every stage up to each selected index stays nonterminated. This hides
the totalized-owner bookkeeping behind a single source-facing accumulation-point predicate. -/
def IsAccumulationPointOfGeneratedIterates
    (method : WilsonHanPowellMethod n m)
    (xStar : WilsonHanPowellPoint n) : Prop :=
  ∃ φ : ℕ → ℕ,
    StrictMono φ ∧
      (∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j) ∧
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)

/-- Unfolding `method.IsAccumulationPointOfGeneratedIterates xStar` gives the subsequence
encoding of the source accumulation-point hypothesis. -/
theorem isAccumulationPointOfGeneratedIterates_iff
    (method : WilsonHanPowellMethod n m)
    (xStar : WilsonHanPowellPoint n) :
    method.IsAccumulationPointOfGeneratedIterates xStar ↔
      ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
          (∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j) ∧
          Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) :=
  Iff.rfl

end WilsonHanPowellMethod

/-- Helper for Chapter12 Theorem 12.2.3: the generated-subsequence hypothesis already forces
every stage `j ≥ 1` of a Wilson-Han-Powell run to stay active, because a strictly monotone
self-map of `ℕ` dominates the identity. -/
lemma allStagesNotTerminatedOfGeneratedSubsequence
    (method : WilsonHanPowellMethod n m)
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hGeneratedAlongSubsequence :
      ∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j) :
    ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
  intro j hj
  -- Compare stage `j` with the selected index `φ j`.
  exact hGeneratedAlongSubsequence j j hj hφ.le_apply

/-- Helper for Chapter12 Theorem 12.2.3: choose one bounded KKT search multiplier for any
active Wilson-Han-Powell stage. -/
noncomputable def chosenSearchMultiplier
    (method : WilsonHanPowellMethod n m)
    (hSearchMultiplierBound : method.HasBoundedSearchMultipliers)
    (k : ℕ) (hk : 1 ≤ k) (hcont : ¬ method.terminatedAt k) :
    WilsonHanPowellMultiplier m :=
  Classical.choose (hSearchMultiplierBound k hk hcont)

/-- Helper for Chapter12 Theorem 12.2.3: the chosen active-stage search multiplier satisfies
both the sup-norm bound and the subproblem KKT system. -/
theorem chosenSearchMultiplier_spec
    (method : WilsonHanPowellMethod n m)
    (hSearchMultiplierBound : method.HasBoundedSearchMultipliers)
    (k : ℕ) (hk : 1 ≤ k) (hcont : ¬ method.terminatedAt k) :
    ‖chosenSearchMultiplier method hSearchMultiplierBound k hk hcont‖∞ ≤ method.sigma ∧
      WilsonHanPowellSubproblem.SatisfiesKKT (method.subproblemAt k)
        (method.direction k).ofLp
        (chosenSearchMultiplier method hSearchMultiplierBound k hk hcont).ofLp
        0 := by
  -- Unfold the chosen witness back to the stagewise bounded-search-multiplier hypothesis.
  exact Classical.choose_spec (hSearchMultiplierBound k hk hcont)

/-- Helper for Chapter12 Theorem 12.2.3: on `ℝ^m`, the Euclidean norm is controlled by the
source `ℓ∞` norm up to the dimension factor `m`. -/
lemma multiplierNorm_le_nat_mul_linftyNorm
    (lam : WilsonHanPowellMultiplier m) :
    ‖lam‖ ≤ (m : ℝ) * ‖lam‖∞ := by
  -- Compare the Euclidean norm with the transported `ℓ₁` norm, then bound each coordinate by
  -- the common `ℓ∞` control.
  have hcoord :
      ∀ i : Fin m, |lam i| ≤ ‖lam‖∞ := by
    intro i
    simpa [EuclideanSpace.linftyNorm_eq, linftyNorm, lpNorm] using norm_le_pi_norm (lam.ofLp) i
  calc
    ‖lam‖ ≤ ‖lam‖₁ := EuclideanSpace.norm_le_l1Norm lam
    _ = ∑ i : Fin m, |lam i| := EuclideanSpace.l1Norm_eq_sum_abs lam
    _ ≤ ∑ i : Fin m, ‖lam‖∞ := by
          refine Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (m : ℝ) * ‖lam‖∞ := by
          simp [Finset.card_univ, mul_comm]

/-- Helper for Chapter12 Theorem 12.2.3: under `method.IsFor problem`, the recorded constraint
value at stage `k` is the canonical equality-constraint vector `problem.constraintVector x_k`. -/
lemma constraintValueAt_eq_problemConstraintVector
    (problem : EqualityConstrainedProblem n m)
    (method : WilsonHanPowellMethod n m)
    (hMethod : method.IsFor problem)
    (k : ℕ) :
    method.constraintValueAt k = problem.constraintVector (method.iterate k) := by
  -- Evaluate the owner equality at the current iterate.
  simpa [WilsonHanPowellMethod.constraintValueAt] using
    congrFun hMethod.constraintFunction_eq (method.iterate k)

/-- Helper for Chapter12 Theorem 12.2.3: under `method.IsFor problem`, the recorded stage
gradient `g_k` is the canonical gradient `∇ problem.objective (x_k)`. -/
lemma gradientAt_eq_problemGradient
    (problem : EqualityConstrainedProblem n m)
    (method : WilsonHanPowellMethod n m)
    (hMethod : method.IsFor problem)
    (k : ℕ) (hk : 1 ≤ k) :
    method.gradientAt k = gradient problem.objective (method.iterate k) := by
  -- Rewrite the stored `HasGradientAt` certificate through the owner equality and read off the
  -- canonical gradient.
  have hGrad :
      HasGradientAt
        problem.objective
        (method.gradientAt k)
        (method.iterate k) := by
    simpa [WilsonHanPowellMethod.gradientAt, hMethod.objectiveFunction_eq] using
      method.objectiveGradient_hasGradientAt k hk
  exact hGrad.gradient.symm

/-- Helper for Chapter12 Theorem 12.2.3: under `method.IsFor problem`, the recorded Jacobian
`A_k` is the canonical constraint-gradient matrix `problem.constraintGradientMatrix x_k`. -/
lemma constraintJacobianAt_eq_problemConstraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (method : WilsonHanPowellMethod n m)
    (hMethod : method.IsFor problem)
    (k : ℕ) (hk : 1 ≤ k) :
    method.constraintJacobianAt k =
      problem.constraintGradientMatrix (method.iterate k) := by
  -- Identify each recorded Jacobian column with the canonical gradient of the corresponding
  -- constraint component.
  ext row i
  have hGrad :
      HasGradientAt
        (problem.constraint i)
        (wilsonHanPowellConstraintGradient (method.constraintJacobianAt k) i)
        (method.iterate k) := by
    simpa [WilsonHanPowellMethod.constraintJacobianAt, hMethod.constraintFunction_eq] using!
      method.constraintJacobian_hasGradientAt k hk i
  have hColumn :
      wilsonHanPowellConstraintGradient (method.constraintJacobianAt k) i =
        gradient (problem.constraint i) (method.iterate k) :=
    hGrad.gradient.symm
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply,
    WilsonHanPowellMethod.constraintJacobianAt, wilsonHanPowellConstraintGradient_apply] using
    congrArg (fun v : WilsonHanPowellPoint n ↦ v row) hColumn

/-- Helper for Chapter12 Theorem 12.2.3: the selected bounded search multipliers admit a
convergent strict-mono refinement while the already chosen primal subsequence still converges to
the same accumulation point `xStar`. -/
lemma selectedSearchMultiplierHasClusterPoint
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m)
    {xStar : WilsonHanPowellPoint n}
    {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hAllStagesNotTerminated : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hLamBound : method.IsBoundedSearchMultiplierSequence lam) :
    ∃ lamStar : WilsonHanPowellMultiplier m, ∃ χ : ℕ → ℕ,
      StrictMono χ ∧
        Tendsto (fun k : ℕ ↦ method.iterate (φ (χ k) + 1)) atTop (nhds xStar) ∧
        Tendsto (fun k : ℕ ↦ lam (φ (χ k) + 1)) atTop (nhds lamStar) := by
  let selectedMultiplier : ℕ → WilsonHanPowellMultiplier m :=
    fun k : ℕ ↦ lam (φ k + 1)
  have hSelectedBounded :
      Bornology.IsBounded (Set.range selectedMultiplier) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : WilsonHanPowellMultiplier m)).2 ?_
    refine ⟨(m : ℝ) * max method.sigma 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have hk : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hNormBound :
        ‖lam (φ k + 1)‖∞ ≤ method.sigma :=
      (hLamBound (φ k + 1) hk (hAllStagesNotTerminated (φ k + 1) hk)).1
    calc
      ‖lam (φ k + 1)‖ ≤ (m : ℝ) * ‖lam (φ k + 1)‖∞ :=
        multiplierNorm_le_nat_mul_linftyNorm (lam (φ k + 1))
      _ ≤ (m : ℝ) * max method.sigma 0 := by
            gcongr
            exact le_trans hNormBound (le_max_left _ _)
  obtain ⟨lamStar, _hClosure, χ, hχ, hχTendsto⟩ :=
    tendsto_subseq_of_bounded hSelectedBounded
      (fun k : ℕ ↦ by exact ⟨k, rfl⟩)
  have hxRefined :
      Tendsto (fun k : ℕ ↦ method.iterate (φ (χ k) + 1)) atTop (nhds xStar) := by
    convert hxStar.comp hχ.tendsto_atTop using 1
    funext k
    rfl
  refine ⟨lamStar, χ, hχ, hxRefined, ?_⟩
  convert hχTendsto using 1
  funext k
  rfl

/-- Helper for Chapter12 Theorem 12.2.3: an explicit bounded search multiplier forces the
recorded search direction to satisfy the linearized equality constraints at every active
stage. -/
lemma searchMultiplierLinearizedFeasibility
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m)
    (hLamBound : method.IsBoundedSearchMultiplierSequence lam)
    {k : ℕ} (hk : 1 ≤ k) (hcont : ¬ method.terminatedAt k) :
    method.constraintValueAt k +
      Matrix.toEuclideanLin (method.constraintJacobianAt k).transpose (method.direction k) = 0 := by
  -- Read the linearized equality system from the active-stage KKT witness.
  have hFeasible : (method.direction k).ofLp ∈ method.subproblemAt k :=
    (hLamBound k hk hcont).2.feasible
  replace hFeasible := (WilsonHanPowellMethod.mem_subproblemAt_iff method k (method.direction k)).mp hFeasible
  simpa [WilsonHanPowellMethod.subproblemFeasible, ReasLib.Optimization.WilsonHanPowell.stageFeasible_iff,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hFeasible

/-- Helper for Chapter12 Theorem 12.2.3: the explicit bounded search multiplier rewrites the
active-stage KKT stationarity equation into the source form
`g_k + B_k d_k = A_k λ_k`. -/
lemma searchMultiplierStationarityEq
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m)
    (hLamBound : method.IsBoundedSearchMultiplierSequence lam)
    {k : ℕ} (hk : 1 ≤ k) (hcont : ¬ method.terminatedAt k) :
    method.gradientAt k +
      Matrix.toEuclideanLin (method.hessianApproximation k) (method.direction k) =
        Matrix.toEuclideanLin (method.constraintJacobianAt k) (lam k) := by
  -- Transport the matrix identity from the subproblem owner back to Euclidean-space vectors.
  have hStationarity :=
    (hLamBound k hk hcont).2.stationarity
  simpa [WilsonHanPowellMethod.subproblemAt, ReasLib.Optimization.WilsonHanPowell.stageSubproblem,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrArg (WithLp.toLp 2) hStationarity

/-- Helper for Chapter12 Theorem 12.2.3: if a selected primal tail converges to `xStar` and the
corresponding directions converge to `0`, then the linearized-feasibility identity forces
`problem.constraintVector xStar = 0`. -/
lemma constraintVector_eq_zero_of_selectedTail
    (problem : EqualityConstrainedProblem n m)
    (method : WilsonHanPowellMethod n m)
    (hMethod : method.IsFor problem)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (lam : ℕ → WilsonHanPowellMultiplier m)
    (hLamBound : method.IsBoundedSearchMultiplierSequence lam)
    {ψ : ℕ → ℕ}
    {xStar : WilsonHanPowellPoint n}
    (hAllStagesNotTerminated : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hx :
      Tendsto (fun k : ℕ ↦ method.iterate (ψ k + 1)) atTop (nhds xStar))
    (hd :
      Tendsto (fun k : ℕ ↦ method.direction (ψ k + 1)) atTop
        (nhds (0 : WilsonHanPowellPoint n))) :
    problem.constraintVector xStar = 0 := by
  have hConstraintTail :
      Tendsto
        (fun k : ℕ ↦ method.constraintValueAt (ψ k + 1))
        atTop
        (nhds (problem.constraintVector xStar)) := by
    -- Rewrite the stage constraint values through the fixed owner and compose with the primal
    -- convergence.
    have hConstraintValue :
        ∀ k : ℕ,
          method.constraintValueAt (ψ k + 1) =
            problem.constraintVector (method.iterate (ψ k + 1)) := by
      intro k
      exact constraintValueAt_eq_problemConstraintVector problem method hMethod (ψ k + 1)
    have hConstraintContinuous :
        Continuous problem.constraintVector := by
      have hCoordContinuous :
          Continuous
            (fun x : WilsonHanPowellPoint n ↦ fun i : Fin m ↦ problem.constraint i x) :=
        continuous_pi fun i ↦ (hConstraintC1 i).continuous
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hCoordContinuous
    have hConstraintIterate :
        Tendsto
          (fun k : ℕ ↦
            problem.constraintVector (method.iterate (ψ k + 1)))
          atTop
          (nhds (problem.constraintVector xStar)) := by
      exact hConstraintContinuous.continuousAt.tendsto.comp hx
    simpa [hConstraintValue] using hConstraintIterate
  have hJacobianTail :
      Tendsto
        (fun k : ℕ ↦
          method.constraintJacobianAt (ψ k + 1))
        atTop
        (nhds (problem.constraintGradientMatrix xStar)) := by
    -- Transport the recorded Jacobian through the theorem-local owner bridge and then use the
    -- continuity of `x ↦ A(x)`.
    have hJacobianValue :
        ∀ k : ℕ,
          method.constraintJacobianAt (ψ k + 1) =
            problem.constraintGradientMatrix (method.iterate (ψ k + 1)) := by
      intro k
      exact
        constraintJacobianAt_eq_problemConstraintGradientMatrix
          problem method hMethod (ψ k + 1)
          (Nat.succ_le_succ (Nat.zero_le _))
    have hJacobianIterate :
        Tendsto
          (fun k : ℕ ↦
            problem.constraintGradientMatrix (method.iterate (ψ k + 1)))
          atTop
          (nhds (problem.constraintGradientMatrix xStar)) := by
      exact (whp_constraintGradientMatrix_continuous problem hConstraintC1).continuousAt.tendsto.comp hx
    simpa [hJacobianValue] using hJacobianIterate
  have hActionTail :
      Tendsto
        (fun k : ℕ ↦
          Matrix.toEuclideanLin
            (method.constraintJacobianAt (ψ k + 1)).transpose
            (method.direction (ψ k + 1)))
        atTop
        (nhds (0 : WilsonHanPowellMultiplier m)) := by
    -- Rewrite each coordinate as a dot product of one constraint gradient with the vanishing
    -- direction tail.
    have hActionCoord :
      Tendsto
        (fun k : ℕ ↦
          fun i : Fin m ↦
            (Matrix.toEuclideanLin
              (method.constraintJacobianAt (ψ k + 1)).transpose
              (method.direction (ψ k + 1))).ofLp i)
        atTop
        (nhds (0 : Fin m → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      have hGradientValue :
          ∀ k : ℕ,
            wilsonHanPowellConstraintGradient
                (method.constraintJacobianAt (ψ k + 1))
                i =
              gradient (problem.constraint i) (method.iterate (ψ k + 1)) := by
        intro k
        have hJacobianEq :=
          constraintJacobianAt_eq_problemConstraintGradientMatrix
            problem method hMethod (ψ k + 1)
            (Nat.succ_le_succ (Nat.zero_le _))
        have hColumn :
            wilsonHanPowellConstraintGradient
                (method.constraintJacobianAt (ψ k + 1))
                i =
              wilsonHanPowellConstraintGradient
                (problem.constraintGradientMatrix (method.iterate (ψ k + 1)))
                i := by
          simpa using congrArg (fun A ↦ wilsonHanPowellConstraintGradient A i) hJacobianEq
        calc
          wilsonHanPowellConstraintGradient
              (method.constraintJacobianAt (ψ k + 1))
              i =
            wilsonHanPowellConstraintGradient
              (problem.constraintGradientMatrix (method.iterate (ψ k + 1)))
              i := hColumn
          _ = gradient (problem.constraint i) (method.iterate (ψ k + 1)) := by
                ext row
                simp [EqualityConstrainedProblem.constraintGradientMatrix_apply,
                  wilsonHanPowellConstraintGradient_apply]
      have hGradientContinuous :
          Continuous (gradient (problem.constraint i)) := by
        have hGradientAux :
            Continuous
              (fun x : WilsonHanPowellPoint n ↦
                (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
                  (fderiv ℝ (problem.constraint i) x)) :=
          (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm.continuous.comp
            ((hConstraintC1 i).continuous_fderiv one_ne_zero)
        change
          Continuous
            (fun x : WilsonHanPowellPoint n ↦
              (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
                (fderiv ℝ (problem.constraint i) x))
        exact hGradientAux
      have hGradientIterate :
          Tendsto
            (fun k : ℕ ↦
              gradient (problem.constraint i) (method.iterate (ψ k + 1)))
            atTop
            (nhds (gradient (problem.constraint i) xStar)) := by
        exact hGradientContinuous.continuousAt.tendsto.comp hx
      have hConstraintGradientTail :
          Tendsto
            (fun k : ℕ ↦
              wilsonHanPowellConstraintGradient
                (method.constraintJacobianAt (ψ k + 1))
                i)
            atTop
            (nhds (gradient (problem.constraint i) xStar)) := by
        simpa [hGradientValue] using hGradientIterate
      have hConstraintGradientTail' :
          Tendsto
            (fun k : ℕ ↦
              wilsonHanPowellConstraintGradient
                (method.constraintJacobianAt (ψ k + 1))
                i)
            atTop
            (nhds (gradient (problem.constraint i) xStar)) := by
        exact hConstraintGradientTail
      have hInnerTail :
          Tendsto
            (fun k : ℕ ↦
              inner ℝ
                (wilsonHanPowellConstraintGradient
                  (method.constraintJacobianAt (ψ k + 1))
                  i)
                (method.direction (ψ k + 1)))
            atTop
            (nhds
              (inner ℝ (gradient (problem.constraint i) xStar)
                (0 : WilsonHanPowellPoint n))) := by
        exact
          continuous_inner.continuousAt.tendsto.comp
            (hConstraintGradientTail'.prodMk_nhds hd)
      have hCoordTail :
          Tendsto
            (fun k : ℕ ↦
              ((Matrix.toEuclideanLin
                  (method.constraintJacobianAt (ψ k + 1)).transpose
                  (method.direction (ψ k + 1))).ofLp i))
            atTop
            (nhds (0 : ℝ)) := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, PiLp.inner_apply,
          dotProduct, mul_comm, PiLp.toLp_apply, wilsonHanPowellConstraintGradient_apply] using
          hInnerTail
      simpa using hCoordTail
    have hActionTail' :
        Tendsto
          (fun k : ℕ ↦
            WithLp.toLp 2
              (fun i : Fin m ↦
                ((method.constraintJacobianAt (ψ k + 1)).transpose.mulVec
                  (method.direction (ψ k + 1)).ofLp) i))
          atTop
          (nhds (WithLp.toLp 2 (0 : Fin m → ℝ))) := by
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp hActionCoord
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hActionTail'
  have hZeroTail :
      Tendsto
        (fun k : ℕ ↦
          method.constraintValueAt (ψ k + 1) +
            Matrix.toEuclideanLin
              (method.constraintJacobianAt (ψ k + 1)).transpose
              (method.direction (ψ k + 1)))
        atTop
        (nhds (0 : WilsonHanPowellMultiplier m)) := by
    -- Each selected stage satisfies the linearized equality system exactly.
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.Eventually.of_forall fun k ↦
      searchMultiplierLinearizedFeasibility
        method lam hLamBound
        (hk := Nat.succ_le_succ (Nat.zero_le _))
        (hcont := hAllStagesNotTerminated (ψ k + 1) (Nat.succ_le_succ (Nat.zero_le _)))] with k hk
    simpa using hk.symm
  have hSumTail :
      Tendsto
        (fun k : ℕ ↦
          method.constraintValueAt (ψ k + 1) +
            Matrix.toEuclideanLin
              (method.constraintJacobianAt (ψ k + 1)).transpose
              (method.direction (ψ k + 1)))
        atTop
        (nhds (problem.constraintVector xStar + 0)) := by
    exact hConstraintTail.add hActionTail
  have :
      problem.constraintVector xStar + 0 = 0 := by
    exact tendsto_nhds_unique hSumTail hZeroTail
  simpa using this

/-- Helper for Chapter12 Theorem 12.2.3: if a selected direction tail does not converge to
`0`, then some positive norm lower bound occurs frequently along that tail. -/
private lemma frequentlyNormGe_of_not_tendsto_zero
    (u : ℕ → WilsonHanPowellPoint n)
    (hNot : ¬ Tendsto u atTop (nhds (0 : WilsonHanPowellPoint n))) :
    ∃ η > 0, ∃ᶠ k in atTop, η ≤ ‖u k‖ := by
  -- Failure of metric convergence to `0` yields a positive lower bound infinitely often.
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨η, hη, hFreq⟩
  refine ⟨η, hη, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [dist_eq_norm] using hk

/-- Helper for Chapter12 Theorem 12.2.3: if the selected directions fail to converge to `0`,
one can refine the subsequence so that the direction norms stay uniformly bounded below while
the primal and multiplier limits are preserved. -/
private lemma refineSubsequenceWithPositiveDirectionNorm
    (method : WilsonHanPowellMethod n m)
    (lam : ℕ → WilsonHanPowellMultiplier m)
    {ψ : ℕ → ℕ}
    {xStar : WilsonHanPowellPoint n}
    {lamStar : WilsonHanPowellMultiplier m}
    (hx :
      Tendsto (fun k : ℕ ↦ method.iterate (ψ k + 1)) atTop (nhds xStar))
    (hLam :
      Tendsto (fun k : ℕ ↦ lam (ψ k + 1)) atTop (nhds lamStar))
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ method.direction (ψ k + 1)) atTop
        (nhds (0 : WilsonHanPowellPoint n))) :
    ∃ η > 0, ∃ κ : ℕ → ℕ,
      StrictMono κ ∧
      (∀ k : ℕ, η ≤ ‖method.direction (ψ (κ k) + 1)‖) ∧
      Tendsto (fun k : ℕ ↦ method.iterate (ψ (κ k) + 1)) atTop (nhds xStar) ∧
      Tendsto (fun k : ℕ ↦ lam (ψ (κ k) + 1)) atTop (nhds lamStar) := by
  rcases
      frequentlyNormGe_of_not_tendsto_zero
        (fun k : ℕ ↦ method.direction (ψ k + 1))
        hNot with
    ⟨η, hη, hFreq⟩
  obtain ⟨κ, hκ, hκBound⟩ := Filter.extraction_of_frequently_atTop hFreq
  refine ⟨η, hη, κ, hκ, ?_, ?_, ?_⟩
  · intro k
    exact hκBound k
  · -- Compose the primal limit with the extracted strict-mono refinement.
    convert hx.comp hκ.tendsto_atTop using 1
    funext k
    rfl
  · -- Compose the multiplier limit with the same refinement.
    convert hLam.comp hκ.tendsto_atTop using 1
    funext k
    rfl

/-- Helper for Chapter12 Theorem 12.2.3: the Jacobian action
`Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam` is the multiplier-weighted
constraint-gradient combination at `x`. -/
private lemma constraintGradientMatrixAction_eq_constraintGradientCombination
    (problem : EqualityConstrainedProblem n m)
    (x : WilsonHanPowellPoint n)
    (lam : WilsonHanPowellMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vectors coordinatewise after unfolding the matrix action and the gradient sum.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Theorem 12.2.3: pointwise `C¹` regularity at `x` is enough to rewrite
the equality-constrained Lagrangian gradient as `∇ f(x) - A(x) λ`. -/
private lemma gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
    (problem : EqualityConstrainedProblem n m)
    (x : WilsonHanPowellPoint n)
    (lam : WilsonHanPowellMultiplier m)
    (hObjectiveC1At : ContDiffAt ℝ 1 problem.objective x)
    (hConstraintC1At : ∀ i : Fin m, ContDiffAt ℝ 1 (problem.constraint i) x) :
    gradient (fun y : WilsonHanPowellPoint n ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  let bridge := problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem
  have hToLp : ContDiffAt ℝ 1 (WithLp.toLp 2 : (Fin n → ℝ) → WilsonHanPowellPoint n) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 1 bridge.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 1 (bridge.constraint i) x.ofLp := by
    constructor
    · -- The bridge objective is the source objective precomposed with the linear `toLp` map.
      change ContDiffAt ℝ 1 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [bridge, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC1At.comp x.ofLp hToLp
    · intro i
      -- Each transported equality constraint is the original constraint precomposed with `toLp`.
      change ContDiffAt ℝ 1 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [bridge, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC1At i).comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ bridge.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      bridge.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      bridge x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      bridge.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m,
        bridge.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      bridge.euclideanLagrangian lam.ofLp =
        fun y : WilsonHanPowellPoint n ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Chapter 8 Euclidean Lagrangian directly through the equality-only bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [bridge, StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the Chapter 8 identity into the native Chapter 12 Jacobian-action surface.
  simpa [bridge, EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrixAction_eq_constraintGradientCombination] using hGradientEq

/-- Helper for Chapter12 Theorem 12.2.3: feasibility together with the residual equation
`∇ f(xStar) - A(xStar) λStar = 0` already gives `problem.IsKKTPoint xStar λStar`. -/
lemma isKKTPointOfConstraintVectorEqZeroAndStationarityResidual
    (problem : EqualityConstrainedProblem n m)
    (xStar : WilsonHanPowellPoint n)
    (lamStar : WilsonHanPowellMultiplier m)
    (hObjectiveC1At : ContDiffAt ℝ 1 problem.objective xStar)
    (hConstraintC1At : ∀ i : Fin m, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (hConstraint : problem.constraintVector xStar = 0)
    (hStationarity :
      gradient problem.objective xStar -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lamStar = 0) :
    problem.IsKKTPoint xStar lamStar := by
  rw [EqualityConstrainedProblem.isKKTPoint_iff]
  constructor
  · -- Feasibility is exactly vanishing of the equality-constraint vector.
    change xStar ∈ problem.feasibleSet
    refine (problem.mem_feasibleSet_iff xStar).2 ?_
    intro i
    have hi : problem.constraintVector xStar i = 0 := by
      exact congrArg (fun v : WilsonHanPowellMultiplier m ↦ v i) hConstraint
    simpa using hi
  · -- Replace the Lagrangian gradient by the residual's stationarity block.
    rw [gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff]
    · exact hStationarity
    · exact hObjectiveC1At
    · exact hConstraintC1At

/-- Helper for Chapter12 Theorem 12.2.3: the exact-penalty value corrected by the tail of the
line-search errors is antitone along the active stages. This is the clean telescoping package
for the source inequalities `(12.2.25)`-`(12.2.27)`. -/
lemma penaltyWithTailError_antitone
    (method : WilsonHanPowellMethod n m)
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Antitone
      (fun k : ℕ ↦
        method.toStandardPenaltyProblem.nonsmoothExactPenalty
            (fun c ↦ c.l1Norm)
            method.sigma
            (method.iterate (k + 1)) +
          ∑' t : ℕ, method.lineSearchError (k + 1 + t)) := by
  let stagePenalty : ℕ → ℝ := fun k ↦
    method.toStandardPenaltyProblem.nonsmoothExactPenalty
      (fun c ↦ c.l1Norm)
      method.sigma
      (method.iterate (k + 1))
  let tailError : ℕ → ℝ := fun k ↦
    ∑' t : ℕ, method.lineSearchError (k + 1 + t)
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hkNext : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hNotTerminated : ¬ method.terminatedAt (k + 1) :=
    hAllStagesNotTerminated (k + 1) hkNext
  have hApproximateStep :
      method.approximatePenaltyStepAt (k + 1) :=
    method.approximatePenaltyStep_at hkNext hNotTerminated
  have hIterateSucc :
      method.iterate (k + 2) =
        wilsonHanPowellTrialPoint
          (method.iterate (k + 1))
          (method.direction (k + 1))
          (method.stepSize (k + 1)) :=
    method.iterate_succ_eq_trialPoint hkNext hNotTerminated
  have hPenaltyStep :
      stagePenalty (k + 1) ≤ stagePenalty k + method.lineSearchError (k + 1) := by
    rw [WilsonHanPowellMethod.approximatePenaltyStepAt_iff, ReasLib.Optimization.WilsonHanPowell.isApproximatePenaltyStep_iff]
      at hApproximateStep
    rcases hApproximateStep with ⟨_hStepMem, hCompare⟩
    have hZeroMem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) method.delta := by
      exact ⟨le_rfl, method.delta_pos.le⟩
    have hCompareZero := hCompare 0 hZeroMem
    -- Compare the accepted trial point with the zero-step competitor on the same ray.
    simpa [stagePenalty, hIterateSucc, wilsonHanPowellTrialPoint_eq, ReasLib.Optimization.WilsonHanPowell.trialPoint_eq]
      using hCompareZero
  have hTailSplit :
      tailError k = method.lineSearchError (k + 1) + tailError (k + 1) := by
    have hTailSummable :
        Summable (fun t : ℕ ↦ method.lineSearchError (k + 1 + t)) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (summable_nat_add_iff k).2 method.lineSearchError_summable
    -- Split the corrected tail at its first term.
    simpa [tailError, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Summable.tsum_eq_zero_add hTailSummable)
  calc
    stagePenalty (k + 1) + tailError (k + 1)
        ≤ stagePenalty k + method.lineSearchError (k + 1) + tailError (k + 1) := by
            linarith
    _ = stagePenalty k + tailError k := by
          rw [hTailSplit]
          ring

end Chapter12Theorem1223
