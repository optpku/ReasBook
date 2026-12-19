/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Sequences
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_7_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_6_2
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Regularity
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Bridge
import SunYuanOptimizationTheoryMethods.Chapter12.SmoothExactPenaltyMethodSourceRun

noncomputable section

open Filter

section Chapter12Lemma1272

variable {n m : ℕ}
private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter12 Lemma 12.7.2: once a terminated stage `j` lies strictly before `k`,
the source-facing search direction at stage `k` is frozen to `0`. -/
private lemma sourceSearchDirection_eq_zero_of_terminated_before
    (method : SmoothExactPenaltyMethod n m) {j k : ℕ}
    (hj1 : 1 ≤ j) (hjTerm : method.terminatedAt j) (hjk : j < k) :
    method.sourceSearchDirection k = 0 := by
  -- An earlier terminated stage activates the frozen branch in the source definition.
  have hPast : ∃ l : ℕ, 1 ≤ l ∧ l < k ∧ method.terminatedAt l := ⟨j, hj1, hjk, hjTerm⟩
  simp [SmoothExactPenaltyMethod.sourceSearchDirection, hPast]

/-- Helper for Chapter12 Lemma 12.7.2: if no positive stage below `k + 1` terminates, then the
carried stage-start penalty parameter at stage `k + 1` is still the initial value. -/
private lemma sigmaStart_eq_initialSigma_of_noTerminationPrefix
    (method : SmoothExactPenaltyMethod n m)
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (k : ℕ)
    (hNoTerminationBefore : ∀ j : ℕ, 1 ≤ j → j < k + 1 → ¬ method.terminatedAt j) :
    method.sigmaStart (k + 1) = method.initialSigma := by
  induction k with
  | zero =>
      -- Stage `1` starts from the initial penalty parameter by definition.
      simpa using method.sigmaStart_one
  | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hcont : ¬ method.terminatedAt (k + 1) :=
        hNoTerminationBefore (k + 1) hk1 (Nat.lt_succ_self (k + 1))
      have hCarry :
          method.sigmaStart ((k + 1) + 1) =
            method.sigma (k + 1) (method.acceptedInnerIndex (k + 1)) :=
        method.sigmaStart_succ_eq_sigma hk1 hcont
      have hInner :
          method.sigma (k + 1) (method.acceptedInnerIndex (k + 1)) =
            method.sigmaStart (k + 1) :=
        hSigmaInnerLoop_eq_sigmaStart (k + 1) hk1 hcont _ le_rfl
      -- Step 4 carries the accepted inner-loop sigma forward, and the active inner loop keeps
      -- that accepted sigma equal to the stage-start parameter.
      calc
        method.sigmaStart ((k + 1) + 1)
            = method.sigma (k + 1) (method.acceptedInnerIndex (k + 1)) := hCarry
        _ = method.sigmaStart (k + 1) := hInner
        _ = method.initialSigma := by
            apply ih
            intro j hj1 hjlt
            exact hNoTerminationBefore j hj1 (lt_trans hjlt (Nat.lt_succ_self (k + 1)))

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, every positive-stage carried
penalty parameter `sigmaStart k` agrees with the initial value. -/
private lemma sigmaStart_eq_initialSigma_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {k : ℕ} (hk : 1 ≤ k) :
    method.sigmaStart k = method.initialSigma := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨t, rfl⟩
  -- Repackage the global no-termination hypothesis into the prefix form expected by the
  -- induction lemma.
  exact
    sigmaStart_eq_initialSigma_of_noTerminationPrefix
      method
      hSigmaInnerLoop_eq_sigmaStart
      t
      (fun j hj1 _hjlt ↦ hNoTermination j hj1)

/-- Helper for Chapter12 Lemma 12.7.2: at the first terminated stage, the source-facing penalty
parameter is exactly the carried stage-start penalty parameter. -/
private lemma sourcePenaltyParameter_eq_sigmaStart_of_firstTermination
    (method : SmoothExactPenaltyMethod n m) {j0 : ℕ}
    (hj0_term : method.terminatedAt j0)
    (hNoEarlier : ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j) :
    sourcePenaltyParameter method j0 0 = method.sigmaStart j0 := by
  have hNoPast : ¬ ∃ j : ℕ, 1 ≤ j ∧ j < j0 ∧ method.terminatedAt j := by
    intro hPast
    rcases hPast with ⟨j, hj1, hjlt, hjterm⟩
    exact hNoEarlier j hj1 hjlt hjterm
  -- The first source branch is absent and the second branch keeps the carried start value.
  simp [sourcePenaltyParameter, hNoPast, hj0_term]

/-- Helper for Chapter12 Lemma 12.7.2: after the first terminated stage, the source-facing
penalty parameters freeze at that stage's carried `sigmaStart`. -/
private lemma sourcePenaltyParameter_eq_sigmaStart_of_firstTermination_tail
    (method : SmoothExactPenaltyMethod n m) {j0 k i : ℕ}
    (hj0_ge1 : 1 ≤ j0) (hj0_term : method.terminatedAt j0)
    (hNoEarlier : ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j)
    (hjk : j0 < k) :
    sourcePenaltyParameter method k i = method.sigmaStart j0 := by
  classical
  have hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j :=
    ⟨j0, hj0_ge1, hjk, hj0_term⟩
  have hFindEq : Nat.find hPast = j0 := by
    -- The witness `j0` is admissible for the stage-`k` frozen branch, and first-termination
    -- minimality forces the `Nat.find` witness to be exactly `j0`.
    apply Nat.le_antisymm
    · exact Nat.find_min' hPast ⟨hj0_ge1, hjk, hj0_term⟩
    · by_contra hNotLe
      have hFindSpec := Nat.find_spec hPast
      exact hNoEarlier (Nat.find hPast) hFindSpec.1 (lt_of_not_ge hNotLe) hFindSpec.2.2
  -- The frozen source branch selects the first terminated stage, which is `j0`.
  have hFrozen :
      sourcePenaltyParameter method k i = method.sigmaStart (Nat.find hPast) := by
    simp [sourcePenaltyParameter, hPast]
  simpa [hFindEq] using hFrozen

/-- Helper for Chapter12 Lemma 12.7.2: two feasible stage directions differ by a nullspace
vector of the stage Jacobian. -/
private lemma stageFeasible_sub_difference_in_nullspace
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) {d d' : Point n}
    (hd : method.stageFeasible k d) (hd' : method.stageFeasible k d') :
    (method.constraintJacobian (method.iterate k)).adjoint (d' - d) = 0 := by
  have hdEq := (SmoothExactPenaltyMethod.stageFeasible_iff method k d).1 hd
  have hd'Eq := (SmoothExactPenaltyMethod.stageFeasible_iff method k d').1 hd'
  -- Subtract the two linearized feasibility equations to move into the Jacobian nullspace.
  calc
    (method.constraintJacobian (method.iterate k)).adjoint (d' - d)
        = (method.constraintJacobian (method.iterate k)).adjoint d' -
            (method.constraintJacobian (method.iterate k)).adjoint d := by
            simp
    _ = -method.constraintValue k - (-method.constraintValue k) := by rw [hd'Eq, hdEq]
    _ = 0 := by simp

/-- Helper for Chapter12 Lemma 12.7.2: moving a feasible direction along a nullspace vector of
the stage Jacobian preserves stage feasibility. -/
private lemma stageFeasible_add_smul_of_nullspace
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) {y z : Point n}
    (hy : method.stageFeasible k y)
    (hz : (method.constraintJacobian (method.iterate k)).adjoint z = 0)
    (t : ℝ) :
    method.stageFeasible k (y + t • z) := by
  -- The affine feasibility equation is stable under translations by homogeneous nullspace
  -- directions of the current Jacobian.
  rw [SmoothExactPenaltyMethod.stageFeasible_iff] at hy ⊢
  calc
    (method.constraintJacobian (method.iterate k)).adjoint (y + t • z)
        = (method.constraintJacobian (method.iterate k)).adjoint y +
            t • (method.constraintJacobian (method.iterate k)).adjoint z := by
              simp
    _ = -method.constraintValue k := by simp [hy, hz]

/-- Helper for Chapter12 Lemma 12.7.2: if some positive stage terminates, then the
source-facing search directions are eventually frozen to `0`, so their norms converge to `0`. -/
private lemma sourceSearchDirectionNorm_tendsto_zero_of_firstTermination
    (method : SmoothExactPenaltyMethod n m)
    (hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j) :
    Tendsto
      (fun k : ℕ ↦ ‖method.sourceSearchDirection k‖)
      atTop
      (nhds (0 : ℝ)) := by
  classical
  let j0 := Nat.find hTerminated
  have hj0_ge1 : 1 ≤ j0 := (Nat.find_spec hTerminated).1
  have hj0_term : method.terminatedAt j0 := (Nat.find_spec hTerminated).2
  have hTailZero : ∀ᶠ k in atTop, method.sourceSearchDirection k = 0 := by
    -- After the first terminated stage, the source-facing direction sequence freezes to `0`.
    filter_upwards [eventually_ge_atTop (j0 + 1)] with k hk
    have hj0_lt_k : j0 < k := lt_of_lt_of_le (Nat.lt_succ_self j0) hk
    exact sourceSearchDirection_eq_zero_of_terminated_before method hj0_ge1 hj0_term hj0_lt_k
  have hTailNormZero :
      ∀ᶠ k in atTop, ‖method.sourceSearchDirection k‖ = 0 := by
    -- Taking norms preserves the eventual zero tail.
    filter_upwards [hTailZero] with k hk
    simp [hk]
  have hTailNormZeroSymm :
      ∀ᶠ k in atTop, (fun _ : ℕ ↦ (0 : ℝ)) k = ‖method.sourceSearchDirection k‖ := by
    filter_upwards [hTailNormZero] with k hk
    simpa using hk.symm
  -- Eventual constancy at `0` gives the limit immediately.
  exact Tendsto.congr' hTailNormZeroSymm tendsto_const_nhds

/-- Helper for Chapter12 Lemma 12.7.2: on a run with no positive terminated stage, the
source-facing search directions agree with the recorded search directions at every index. -/
private lemma sourceSearchDirection_eq_searchDirection_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    method.sourceSearchDirection k = method.searchDirection k := by
  have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    -- Any terminated stage up to `k` would contradict the globally active-run hypothesis.
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjterm⟩
    exact hNoTermination j hj1 hjterm
  exact
    SmoothExactPenaltyMethod.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
      method
      hNoUpToK

/-- Helper for Chapter12 Lemma 12.7.2: the SQP Jacobian owner agrees with the canonical
constraint-gradient matrix viewed as a continuous linear map. -/
private lemma constraintGradientMatrix_apply_eq
    (problem : EqualityConstrainedProblem n m)
    (x : Point n)
    (lam : LagrangeNewtonMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Expand the matrix action and the gradient combination to the same coordinate sum.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Lemma 12.7.2: the SQP Jacobian owner agrees with the canonical
constraint-gradient matrix viewed as a continuous linear map. -/
private lemma problemConstraintJacobian_eq_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (x : Point n) :
    constraintJacobian problem.constraintVector x = problem.constraintGradientMatrix x := by
  -- Both Jacobian owners are defined by the same coordinatewise gradient formula.
  ext row col
  simp [constraintJacobian, EqualityConstrainedProblem.constraintGradientMatrix,
    EqualityConstrainedProblem.constraintVector]

/-- Helper for Chapter12 Lemma 12.7.2: the SQP Jacobian owner agrees with the canonical
constraint-gradient matrix viewed as a continuous linear map. -/
private lemma constraintJacobian_eq_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (x : Point n) :
    method.constraintJacobian x =
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).toContinuousLinearMap := by
  ext lam i
  -- Compare both linear maps on a multiplier and rewrite the matrix action through the
  -- canonical Chapter 12 gradient-combination owner.
  calc
    (method.constraintJacobian x lam) i = (problem.constraintGradientCombination x lam) i := by
      exact congrArg (fun v : Point n ↦ v i) (congrFun (hConstraintJacobian x) lam)
    _ = (Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam) i := by
        exact
          congrArg
            (fun v : Point n ↦ v i)
            (constraintGradientMatrix_apply_eq
              problem
              x
              lam).symm

/-- Helper for Chapter12 Lemma 12.7.2: `method.stageFeasible k d` matches the Chapter 10
matrix-feasible set at the stage iterate `method.iterate k`. -/
private lemma stageFeasible_iff_matrixFeasible
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (k : ℕ) (d : Point n) :
    method.stageFeasible k d ↔
      d ∈ equalitySmoothExactPenaltyFeasibleSet
        problem.constraintGradientMatrix
        (fun _ : Point n ↦ method.constraintValue k)
        (method.iterate k) := by
  let A := problem.constraintGradientMatrix (method.iterate k)
  have hJacobian :
      method.constraintJacobian (method.iterate k) = (Matrix.toEuclideanLin A).toContinuousLinearMap :=
    constraintJacobian_eq_constraintGradientMatrix problem method hConstraintJacobian (method.iterate k)
  have hAdjoint :
      Matrix.toEuclideanLin A.transpose = (Matrix.toEuclideanLin A).adjoint := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
  -- Route correction: normalize the stage-feasibility predicate to the Chapter 10 matrix form
  -- before using projector and nullspace lemmas.
  rw [SmoothExactPenaltyMethod.stageFeasible_iff, mem_equalitySmoothExactPenaltyFeasibleSet_iff]
  rw [hJacobian, ← LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin A)]
  rw [← hAdjoint]
  -- Over `ℝ`, the conjugate transpose is the ordinary transpose, so both sides are the same
  -- affine constraint equation.
  simpa [A, eq_neg_iff_add_eq_zero]

/-- Helper for Chapter12 Lemma 12.7.2: the recorded search direction is stage-feasible at every
positive stage because it solves the recorded SQP subproblem. -/
private lemma searchDirection_stageFeasible
    (method : SmoothExactPenaltyMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    method.stageFeasible k (method.searchDirection k) := by
  -- Feasibility is the first component of the recorded search-direction optimality owner.
  change (method.searchDirection k).ofLp ∈ method.sqpSubproblem k
  exact
    (WilsonHanPowellSubproblem.isSearchDirection_iff_mem_and_forall
      (method.sqpSubproblem k)
      (method.searchDirection k).ofLp).1
      (method.direction_solution_at hk) |>.1

/-- Helper for Chapter12 Lemma 12.7.2: if a normed sequence does not converge to `0`, then some
positive lower norm bound occurs frequently along the tail. -/
private lemma frequentlyNormGe_of_not_tendsto_zero
    {α : Type*} [SeminormedAddCommGroup α]
    (u : ℕ → α)
    (hNot : ¬ Tendsto u atTop (nhds (0 : α))) :
    ∃ η > 0, ∃ᶠ k in atTop, η ≤ ‖u k‖ := by
  -- Failure of metric convergence to `0` yields a fixed radius that the tail misses
  -- infinitely often.
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨η, hη, hFreq⟩
  refine ⟨η, hη, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [dist_eq_norm] using hk

/-- Helper for Chapter12 Lemma 12.7.2: if the actual search-direction norms fail to converge to
`0`, then one can extract a strictly monotone subsequence with a uniform positive norm lower
bound. -/
private lemma refineSubsequenceWithPositiveSearchDirectionNorm
    (method : SmoothExactPenaltyMethod n m)
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ ‖method.searchDirection k‖) atTop (nhds (0 : ℝ))) :
    ∃ η > 0, ∃ κ : ℕ → ℕ,
      StrictMono κ ∧
      ∀ k : ℕ, η ≤ ‖method.searchDirection (κ k)‖ := by
  rcases
      frequentlyNormGe_of_not_tendsto_zero
        (fun k : ℕ ↦ method.searchDirection k)
        (by
          intro hZero
          exact hNot <| by simpa using Tendsto.norm hZero) with
    ⟨η, hη, hFreq⟩
  obtain ⟨κ, hκ, hκBound⟩ := Filter.extraction_of_frequently_atTop hFreq
  -- The extracted strict-mono tail preserves the same positive lower norm bound.
  exact ⟨η, hη, κ, hκ, hκBound⟩

/-- Helper for Chapter12 Lemma 12.7.2: a strictly monotone natural-number subsequence stays on
or above the diagonal, so any shifted tail index remains beyond the shift. -/
private lemma self_le_of_strictMono_nat
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ∀ i : ℕ, i ≤ κ i := by
  intro i
  induction i with
  | zero =>
      exact Nat.zero_le _
  | succ i ih =>
      -- Each strict step moves past the previous lower bound, so the sequence dominates `id`.
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hκ (Nat.lt_succ_self i)))

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the accepted penalty
parameter eventually agrees with one fixed positive source-facing value. -/
private lemma acceptedSigma_eq_sourcePenalty_on_noTermination_tail
    (method : SmoothExactPenaltyMethod n m)
    (hPenaltyStabilizes : ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt method k')
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ 0 < sourcePenaltyParameter method k0 0 ∧
      ∀ k : ℕ, k0 ≤ k →
        method.sigma k (method.acceptedInnerIndex k) = sourcePenaltyParameter method k0 0 := by
  rcases hPenaltyStabilizes with ⟨k0, hk0, hStabilizes⟩
  refine ⟨k0, hk0, hStabilizes.sigmaZero_pos, ?_⟩
  intro k hk
  have hk_ge1 : 1 ≤ k := le_trans hk0 hk
  have hkTerm : ¬ method.terminatedAt k := hNoTermination k hk_ge1
  have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  have hNoPast : ¬ ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j := by
    intro hPast
    rcases hPast with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  have hIdx :
      IsSourcePenaltyParameterIndex method k (method.acceptedInnerIndex k) := by
    -- On the active run, the accepted index is a genuine source-facing Step-3 index.
    simp [IsSourcePenaltyParameterIndex, hNoPast, hkTerm]
  have hStable :=
    hStabilizes.eventually_eq k hk (method.acceptedInnerIndex k) hIdx
  have hSourceEq :
      sourcePenaltyParameter method k (method.acceptedInnerIndex k) =
        method.sigma k (method.acceptedInnerIndex k) :=
    sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method hk_ge1 hNoUpToK
  -- Rewrite the stabilized source-facing parameter back to the recorded accepted sigma.
  exact hSourceEq.symm.trans hStable

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the actual iterate sequence
inherits boundedness from the source-facing iterate sequence. -/
private lemma actualIterates_bounded_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Bornology.IsBounded (Set.range method.iterate) := by
  refine hx_bounded.subset ?_
  intro x hx
  rcases hx with ⟨k, rfl⟩
  have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  -- On the active run, the source-facing iterate is exactly the recorded iterate.
  exact ⟨k, SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt method hNoUpToK⟩

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the actual search-direction
sequence inherits boundedness from the source-facing search-direction sequence. -/
private lemma actualSearchDirections_bounded_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Bornology.IsBounded (Set.range method.searchDirection) := by
  refine hd_bounded.subset ?_
  intro d hd
  rcases hd with ⟨k, rfl⟩
  -- The source-facing search directions coincide with the actual ones on the active run.
  exact ⟨k, sourceSearchDirection_eq_searchDirection_of_noTermination method hNoTermination k⟩

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the actual Hessian-model
sequence inherits boundedness from the source-facing Hessian sequence. -/
private lemma actualHessianOperators_bounded_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Bornology.IsBounded (Set.range method.hessianOperator) := by
  refine hB_bounded.subset ?_
  intro B hB
  rcases hB with ⟨k, rfl⟩
  have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  -- The source-facing Hessian model is exactly the recorded one before termination.
  exact ⟨k, SmoothExactPenaltyMethod.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt
    method hNoUpToK⟩

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the nullspace-curvature
hypothesis can be rewritten from the source-facing sequences to the actual stage data. -/
private lemma nullspaceCurvature_actual_of_noTermination
    (method : SmoothExactPenaltyMethod n m)
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.sourceIterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
      (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
        δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d) := by
  let _ := hδ
  intro k hk d hd
  have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  have hIterEq :
      method.sourceIterate k = method.iterate k :=
    SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt method hNoUpToK
  have hHessianEq :
      method.sourceHessianOperator k = method.hessianOperator k :=
    SmoothExactPenaltyMethod.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt
      method hNoUpToK
  have hBase :
      δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d) :=
    hNullspaceCurvature k hk d (by simpa [hIterEq] using hd)
  -- Rewrite the source-facing curvature inequality back to the actual stage data.
  simpa [hHessianEq] using hBase

/-- Helper for Chapter12 Lemma 12.7.2: once the source-facing penalty parameter has stabilized
on an active tail, the accepted Step-3 slope condition can be rewritten using that fixed tail
value `σ̄`. -/
private lemma acceptedSlope_atFixedSigmaTail
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem method k i (method.sigma k i))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {k0 k : ℕ} (hk0 : 1 ≤ k0) (hk : k0 ≤ k)
    (hSigmaTailEq :
      ∀ l : ℕ, k0 ≤ l →
        method.sigma l (method.acceptedInnerIndex l) = sourcePenaltyParameter method k0 0) :
    method.phiDerivAtZero k (method.acceptedInnerIndex k) ≤
        -((1 / 2 : ℝ) *
            (inner ℝ
                (method.searchDirection k)
                (method.hessianOperator k (method.searchDirection k)) +
              sourcePenaltyParameter method k0 0 *
                ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ∧
      -((1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection k)
              (method.hessianOperator k (method.searchDirection k)) +
            sourcePenaltyParameter method k0 0 *
              ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤
        -((1 / 4 : ℝ) *
            sourcePenaltyParameter method k0 0 *
            ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ)) := by
  have hk_ge1 : 1 ≤ k := le_trans hk0 hk
  have hkTerm : ¬ method.terminatedAt k := hNoTermination k hk_ge1
  have hSlope :=
    hSigmaAdmissible
      k
      hk_ge1
      hkTerm
      (method.acceptedInnerIndex k)
      le_rfl
  -- Normalize the accepted sigma once on the stabilized active tail.
  rw [satisfiesSmoothExactPenaltySlopeCondition_iff] at hSlope
  simpa [hSigmaTailEq k hk] using hSlope

/-- Helper for Chapter12 Lemma 12.7.2: once a live Step-3 penalty parameter is known to equal a
fixed positive value `σ̄`, the recorded slope admissibility condition rewrites directly to the
same fixed-`σ̄` estimate. -/
private lemma liveSlopeAtFixedSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem method k i (method.sigma k i))
    {k i : ℕ} {σbar : ℝ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hi : i ≤ method.acceptedInnerIndex k)
    (hSigma : method.sigma k i = σbar) :
    method.phiDerivAtZero k i ≤
        -((1 / 2 : ℝ) *
            (inner ℝ
                (method.searchDirection k)
                (method.hessianOperator k (method.searchDirection k)) +
              σbar *
                ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ∧
      -((1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection k)
              (method.hessianOperator k (method.searchDirection k)) +
            σbar *
              ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤
        -((1 / 4 : ℝ) *
            σbar *
            ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ)) := by
  have hSlope := hSigmaAdmissible k hk hNotTerminated i hi
  -- Rewrite the live penalty parameter to the fixed tail value before reading off `(12.7.7)`.
  rw [satisfiesSmoothExactPenaltySlopeCondition_iff] at hSlope
  simpa [hSigma] using hSlope

/-- Helper for Chapter12 Lemma 12.7.2: along a convergent selected tail, the Jacobian maps keep
one uniform lower norm bound inherited from the full-column-rank limit Jacobian. -/
private lemma selectedTailUniformJacobianLowerBound
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {κ : ℕ → ℕ} {xBar : Point n}
    (hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ lam : LagrangeNewtonMultiplier m,
        γ * ‖lam‖ ≤ ‖method.constraintJacobian (method.iterate (κ t)) lam‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] LagrangeNewtonMultiplier m →L[ℝ] Point n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (LagrangeNewtonMultiplier m →ₗ[ℝ] Point n))).trans
      LinearMap.toContinuousLinearMap
  let A : Point n → LagrangeNewtonMultiplier m →L[ℝ] Point n := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xBar := by
    -- The selected tail inherits continuity from the global `C¹` Jacobian field.
    exact hMatrixToCLMCont.continuousAt.comp
      (whp_constraintGradientMatrix_continuous problem hConstraintC1).continuousAt
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt A xBar := by
    intro y₁ y₂ hEq
    have hEq' :
        method.constraintJacobian xBar y₁ = method.constraintJacobian xBar y₂ := by
      simpa [A, matrixToCLM,
        constraintJacobian_eq_constraintGradientMatrix problem method hConstraintJacobian xBar]
        using hEq
    exact hA_fullColumnRank xBar hEq'
  rcases eventually_uniform_jacobian_norm_lower_bound
      (fun t : ℕ ↦ method.iterate (κ t))
      xBar
      A
      hIterateTendsto
      hAcont
      hAstar with
    ⟨γ, hγ_pos, K, hγ⟩
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro t ht lam
  -- Rewrite the matrix-based lower bound back to the method-owned Jacobian.
  simpa [A, matrixToCLM,
    constraintJacobian_eq_constraintGradientMatrix
      problem
      method
      hConstraintJacobian
      (method.iterate (κ t))] using hγ ht lam

/-- Helper for Chapter12 Lemma 12.7.2: the recorded search direction minimizes the actual SQP
quadratic model against every stage-feasible comparison direction. -/
private lemma subproblemObjective_compare_withStageFeasible
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hSubproblemObjective :
      ∀ k : ℕ, ∀ d : Point n,
        (method.sqpSubproblem k).objective d.ofLp =
          sqpSubproblemObjective
            (gradient problem.objective (method.iterate k))
            (method.hessianOperator k)
            d)
    {k : ℕ} (hk : 1 ≤ k) {y : Point n}
    (hy : method.stageFeasible k y) :
    sqpSubproblemObjective
        (gradient problem.objective (method.iterate k))
        (method.hessianOperator k)
        (method.searchDirection k) ≤
      sqpSubproblemObjective
        (gradient problem.objective (method.iterate k))
        (method.hessianOperator k)
        y := by
  have hDirection :=
    (WilsonHanPowellSubproblem.isSearchDirection_iff_mem_and_forall
      (method.sqpSubproblem k)
      (method.searchDirection k).ofLp).1
      (method.direction_solution_at hk)
  have hCompare := hDirection.2 y.ofLp hy
  -- Rewrite the recorded subproblem objective back to the canonical Chapter 12 quadratic model.
  rw [← hSubproblemObjective, ← hSubproblemObjective]
  exact hCompare

/-- Helper for Chapter12 Lemma 12.7.2: the chosen pseudoinverse produces the minimum-norm
feasible direction for the stage-`k` linearized equality constraints together with the
range witness `A(x_k) π = σ̄ • y`. -/
private lemma minimumNormStageFeasibleDirectionSpec
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {σbar : ℝ} (hσbar : 0 < σbar)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ y : Point n, ∃ π : LagrangeNewtonMultiplier m,
      method.stageFeasible k y ∧
        IsMinOn
          (fun d : Point n ↦ (σbar / 2) * ‖d‖ ^ (2 : ℕ))
          {d : Point n | method.stageFeasible k d}
          y ∧
        method.constraintJacobian (method.iterate k) π = σbar • y := by
  let x := method.iterate k
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let c : Point n → EuclideanSpace ℝ (Fin m) := fun _ : Point n ↦ method.constraintValue k
  have hd0 :
      method.searchDirection k ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- Use the recorded stage-feasibility of the search direction as the affine feasible witness.
    simpa [c, x] using
      (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k
        (method.searchDirection k)).1
        (searchDirection_stageFeasible method hk)
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The Chapter 10 Jacobian owner coincides with the problem's constraint-gradient matrix.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix problem x]
      using hPseudoInv x
  let π :=
    equalitySmoothExactPenaltyMultiplier
      (fun _ : Point n ↦ 0)
      c
      pseudoinverseField
      σbar
      x
  let y : Point n := σbar⁻¹ • Matrix.toEuclideanLin (A x) π
  have hrowProjector :
      Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) = c x :=
    rowProjector_apply_constraint_eq A pseudoinverseField c x hAplus hd0
  have hAπ :
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π) =
        -σbar • c x := by
    -- Specialize the Chapter 10 stationarity computation to the pure minimum-norm case `g = 0`.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π)
          = Matrix.toEuclideanLin ((A x).transpose * A x) π := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (((A x).transpose * A x) * pseudoinverseField x)
            (-σbar • Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp [π, equalitySmoothExactPenaltyMultiplier_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose)
            (-σbar • Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
      _ = -σbar •
            Matrix.toEuclideanLin ((A x).transpose)
              (Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp
      _ = -σbar • Matrix.toEuclideanLin (((A x).transpose) * (pseudoinverseField x).transpose) (c x) := by
              rw [toEuclideanLin_mul_apply]
      _ = -σbar • Matrix.toEuclideanLin ((pseudoinverseField x * A x).transpose) (c x) := by
              simp [Matrix.transpose_mul]
      _ = -σbar • Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) := by
              rw [hAplus.2.2.2]
      _ = -σbar • c x := by
              rw [hrowProjector]
  have hyFeasible :
      y ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- The pseudoinverse candidate satisfies the affine linearized constraints exactly.
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff]
    calc
      Matrix.toEuclideanLin ((A x).transpose) y + c x
          = σbar⁻¹ • Matrix.toEuclideanLin ((A x).transpose)
              (Matrix.toEuclideanLin (A x) π) + c x := by
                simp [y]
      _ = σbar⁻¹ • (-σbar • c x) + c x := by
            rw [hAπ]
      _ = 0 := by
            simp [smul_smul, hσbar.ne', mul_assoc, mul_comm, mul_left_comm]
  have hstationary :
      (fun _ : Point n ↦ 0) x + σbar • y = Matrix.toEuclideanLin (A x) π := by
    -- The same pseudoinverse candidate also satisfies the quadratic stationarity equation.
    calc
      (fun _ : Point n ↦ 0) x + σbar • y
          = 0 + σbar • (σbar⁻¹ • Matrix.toEuclideanLin (A x) π) := by
              rfl
      _ = Matrix.toEuclideanLin (A x) π := by
            simp [smul_smul, hσbar.ne', mul_assoc, mul_comm, mul_left_comm]
  have hMinMatrix :
      IsMinOn
        (equalitySmoothExactPenaltySubproblemObjective (fun _ : Point n ↦ 0) σbar x)
        (equalitySmoothExactPenaltyFeasibleSet A c x)
        y :=
    isMinOn_of_equalitySubproblemStationary A (fun _ : Point n ↦ 0) c σbar x π y
      hσbar hyFeasible hstationary
  have hyStage : method.stageFeasible k y :=
    by
      simpa [c, x] using
        (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k y).2 hyFeasible
  have hRangeWitness :
      method.constraintJacobian (method.iterate k) π = σbar • y := by
    -- Route correction: expose the multiplier witness at the method-owned Jacobian level once,
    -- rather than rebuilding the pseudoinverse stationarity formula inside the main theorem.
    calc
      method.constraintJacobian (method.iterate k) π
          = Matrix.toEuclideanLin (A x) π := by
              simpa [x, A,
                constraintJacobian_eq_constraintGradientMatrix
                  problem
                  method
                  hConstraintJacobian
                  x]
      _ = σbar • y := by
            simpa using hstationary.symm
  refine ⟨y, π, hyStage, ?_, hRangeWitness⟩
  rw [isMinOn_iff]
  intro z hz
  have hzMatrix :
      z ∈ equalitySmoothExactPenaltyFeasibleSet A c x :=
    by
      simpa [c, x] using
        (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k z).1 hz
  -- Transfer the matrix-feasible minimum-norm statement back to the stage-feasible owner.
  simpa [equalitySmoothExactPenaltySubproblemObjective_apply] using hMinMatrix hzMatrix

/-- Helper for Chapter12 Lemma 12.7.2: a positive-penalty minimum-norm feasible direction is
orthogonal to the feasible-gap nullspace direction, so the gap satisfies a Pythagorean norm
identity. -/
private lemma minimumNormFeasible_orthogonalGap
    (method : SmoothExactPenaltyMethod n m) {σbar : ℝ} (hσbar : 0 < σbar)
    {k : ℕ} {y d : Point n}
    (hy : method.stageFeasible k y)
    (hMinOn :
      IsMinOn
        (fun z : Point n ↦ (σbar / 2) * ‖z‖ ^ (2 : ℕ))
        {z : Point n | method.stageFeasible k z}
        y)
    (hd : method.stageFeasible k d) :
    inner ℝ y (d - y) = 0 ∧
      (method.constraintJacobian (method.iterate k)).adjoint (d - y) = 0 ∧
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ) := by
  let z : Point n := d - y
  have hzNull :
      (method.constraintJacobian (method.iterate k)).adjoint z = 0 := by
    simpa [z] using stageFeasible_sub_difference_in_nullspace method k hy hd
  have hLineMin :
      ∀ t : ℝ,
        (σbar / 2) * ‖y‖ ^ (2 : ℕ) ≤
          (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) := by
    intro t
    -- Every affine perturbation of `y` by the nullspace gap stays feasible, so minimality at `y`
    -- controls the whole feasible line.
    exact hMinOn (stageFeasible_add_smul_of_nullspace method k hy hzNull t)
  have hInnerZero : inner ℝ y z = 0 := by
    by_cases hzZero : z = 0
    · simp [hzZero]
    · have hzNormSqPos : 0 < ‖z‖ ^ (2 : ℕ) := by
        have hzNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hzZero
        nlinarith
      let t : ℝ := -(inner ℝ y z) / ‖z‖ ^ (2 : ℕ)
      have hMinT := hLineMin t
      have hGap :
          0 ≤
            t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ) := by
        have hScaled :
            0 ≤
              (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ) := by
          linarith
        have hRewrite :
            (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ) =
              σbar * (t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
          calc
            (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ)
                = (σbar / 2) *
                    (2 * inner ℝ y (t • z) + ‖t • z‖ ^ (2 : ℕ)) := by
                      rw [norm_add_sq_real y (t • z)]
                      ring
            _ = σbar * (inner ℝ y (t • z) + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
                  ring
            _ = σbar * (t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
                  simp [real_inner_smul_right]
        rw [hRewrite] at hScaled
        nlinarith [hScaled, hσbar]
      have hNormSmul :
          ‖t • z‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
        calc
          ‖t • z‖ ^ (2 : ℕ) = (|t| * ‖z‖) ^ (2 : ℕ) := by simp [norm_smul, Real.norm_eq_abs]
          _ = t ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
                rw [pow_two, pow_two]
                calc
                  |t| * ‖z‖ * (|t| * ‖z‖) = |t| * |t| * (‖z‖ * ‖z‖) := by ring
                  _ = t * t * (‖z‖ * ‖z‖) := by
                        have habs : |t| * |t| = t * t := by
                          nlinarith [sq_abs t]
                        rw [habs]
                  _ = t * t * ‖z‖ ^ (2 : ℕ) := by rw [pow_two]
      have hPoly :
          0 ≤ t * inner ℝ y z + (1 / 2 : ℝ) * (t ^ (2 : ℕ)) * ‖z‖ ^ (2 : ℕ) := by
        rw [hNormSmul] at hGap
        simpa [mul_assoc, mul_left_comm, mul_comm] using hGap
      have hValue :
          t * inner ℝ y z + (1 / 2 : ℝ) * (t ^ (2 : ℕ)) * ‖z‖ ^ (2 : ℕ) =
            -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) := by
        dsimp [t]
        field_simp [hzNormSqPos.ne']
        ring_nf
      rw [hValue] at hPoly
      have hNonpos :
          -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) ≤ 0 := by
        have hNumNonpos : -((inner ℝ y z) ^ (2 : ℕ)) ≤ 0 := by
          nlinarith [sq_nonneg (inner ℝ y z)]
        have hDenNonneg : 0 ≤ 2 * ‖z‖ ^ (2 : ℕ) := by positivity
        exact div_nonpos_of_nonpos_of_nonneg hNumNonpos hDenNonneg
      have hZeroFrac :
          -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) = 0 := by
        exact le_antisymm hNonpos hPoly
      have hInnerSqZero : (inner ℝ y z) ^ (2 : ℕ) = 0 := by
        field_simp [hzNormSqPos.ne'] at hZeroFrac
        nlinarith [hZeroFrac]
      exact sq_eq_zero_iff.mp hInnerSqZero
  have hPythagorean :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖z‖ ^ (2 : ℕ) := by
    -- After the gap is orthogonal to the minimum-norm feasible point, the Euclidean norm splits.
    calc
      ‖d‖ ^ (2 : ℕ) = ‖y + z‖ ^ (2 : ℕ) := by simp [z]
      _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y z + ‖z‖ ^ (2 : ℕ) := by
            simpa using norm_add_sq_real y z
      _ = ‖y‖ ^ (2 : ℕ) + ‖z‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
  exact ⟨by simpa [z] using hInnerZero, by simpa [z] using hzNull, by simpa [z] using hPythagorean⟩

/-- Helper for Chapter12 Lemma 12.7.2: along a selected tail, the minimum-norm feasible
comparison directions are controlled by the current constraint residuals, and the residual gap
from the actual search direction lies in the Jacobian nullspace with the induced Pythagorean
norm split. -/
private lemma selectedTailMinimumNormDirectionResidualBound
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (hConstraintValue :
      ∀ k : ℕ, method.constraintValue k = problem.constraintVector (method.iterate k))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {σbar : ℝ} (hσbar : 0 < σbar)
    {κ : ℕ → ℕ} {xBar : Point n}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        ∃ y : Point n,
          method.stageFeasible (κ t) y ∧
            IsMinOn
              (fun d : Point n ↦ (σbar / 2) * ‖d‖ ^ (2 : ℕ))
              {d : Point n | method.stageFeasible (κ t) d}
              y ∧
            γ * ‖y‖ ≤ ‖problem.constraintVector (method.iterate (κ t))‖ ∧
            (method.constraintJacobian (method.iterate (κ t))).adjoint
                (method.searchDirection (κ t) - y) = 0 ∧
            ‖method.searchDirection (κ t)‖ ^ (2 : ℕ) =
              ‖y‖ ^ (2 : ℕ) +
                ‖method.searchDirection (κ t) - y‖ ^ (2 : ℕ) := by
  rcases
      selectedTailUniformJacobianLowerBound
        problem
        method
        hConstraintC1
        hConstraintJacobian
        hA_fullColumnRank
        hIterateTendsto with
    ⟨γ, hγ_pos, K, hγTail⟩
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro t ht
  rcases
      minimumNormStageFeasibleDirectionSpec
        problem
        method
        hConstraintJacobian
        pseudoinverseField
        hPseudoInv
        hσbar
        (hκPos t) with
    ⟨y, π, hy, hMinOn, hRangeEq⟩
  have hRange :
      σbar • y ∈ (method.constraintJacobian (method.iterate (κ t))).range := by
    exact ⟨π, hRangeEq⟩
  have hRangeLower :
      γ * ‖σbar • y‖ ≤
        ‖(method.constraintJacobian (method.iterate (κ t))).adjoint (σbar • y)‖ :=
    adjoint_lower_bound_on_range_of_antilipschitz_map
      (method.constraintJacobian (method.iterate (κ t)))
      hγ_pos
      (hγTail ht)
      hRange
  have hyEq := (SmoothExactPenaltyMethod.stageFeasible_iff method (κ t) y).1 hy
  have hResidualScaled :
      γ * (σbar * ‖y‖) ≤
        σbar * ‖problem.constraintVector (method.iterate (κ t))‖ := by
    -- The range witness lets the adjoint lower bound read the feasible direction through the
    -- current residual.
    simpa [hyEq, hConstraintValue (κ t), norm_smul, Real.norm_of_nonneg hσbar.le,
      mul_assoc, mul_left_comm, mul_comm] using hRangeLower
  have hResidual :
      γ * ‖y‖ ≤ ‖problem.constraintVector (method.iterate (κ t))‖ := by
    nlinarith
  have hSearchFeasible :
      method.stageFeasible (κ t) (method.searchDirection (κ t)) :=
    searchDirection_stageFeasible method (hκPos t)
  rcases
      minimumNormFeasible_orthogonalGap
        method
        hσbar
        hy
        hMinOn
        hSearchFeasible with
    ⟨_hOrth, hGapNull, hGapPythagorean⟩
  exact ⟨y, hy, hMinOn, hResidual, hGapNull, hGapPythagorean⟩

/-- Helper for Chapter12 Lemma 12.7.2: for a fixed positive tail penalty `σ̄`, the Chapter 10
exact-penalty pseudoinverse formula produces a stage-feasible comparison direction together
with its exact stationarity equation. -/
private lemma penalizedComparisonDirection_of_pseudoinverse
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {σbar : ℝ} (hσbar : 0 < σbar)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ y : Point n, ∃ π : LagrangeNewtonMultiplier m,
      method.stageFeasible k y ∧
        IsMinOn
          (fun d : Point n ↦
            equalitySmoothExactPenaltySubproblemObjective
              (fun _ : Point n ↦ gradient problem.objective (method.iterate k))
              σbar
              (method.iterate k)
              d)
          {d : Point n | method.stageFeasible k d}
          y ∧
        gradient problem.objective (method.iterate k) + σbar • y =
          method.constraintJacobian (method.iterate k) π := by
  let x := method.iterate k
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let c : Point n → LagrangeNewtonMultiplier m := fun _ : Point n ↦ method.constraintValue k
  let g : Point n → Point n := fun _ : Point n ↦ gradient problem.objective x
  have hd0 :
      method.searchDirection k ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- Use the recorded SQP feasibility to witness that the affine equality set is nonempty.
    simpa [c, x] using
      (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k
        (method.searchDirection k)).1
        (searchDirection_stageFeasible method hk)
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix problem x]
      using hPseudoInv x
  let π := equalitySmoothExactPenaltyMultiplier g c pseudoinverseField σbar x
  let y : Point n := σbar⁻¹ • (Matrix.toEuclideanLin (A x) π - g x)
  have hrowProjector :
      Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) = c x :=
    rowProjector_apply_constraint_eq A pseudoinverseField c x hAplus hd0
  have hAπ :
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π) =
        Matrix.toEuclideanLin ((A x).transpose) (g x) - σbar • c x := by
    -- Collapse the pseudoinverse multiplier formula to the affine constraint residual.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π)
          = Matrix.toEuclideanLin ((A x).transpose * A x) π := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (((A x).transpose * A x) * pseudoinverseField x)
            (g x - σbar • Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp [π, equalitySmoothExactPenaltyMultiplier_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose)
            (g x - σbar • Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σbar • Matrix.toEuclideanLin ((A x).transpose)
              (Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σbar • Matrix.toEuclideanLin (((A x).transpose) * (pseudoinverseField x).transpose) (c x) := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σbar • Matrix.toEuclideanLin ((pseudoinverseField x * A x).transpose) (c x) := by
              simp [Matrix.transpose_mul]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σbar • Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) := by
              rw [hAplus.2.2.2]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) - σbar • c x := by
              rw [hrowProjector]
  have hyFeasible :
      y ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- The comparison direction satisfies the affine linearized constraints exactly.
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff]
    calc
      Matrix.toEuclideanLin ((A x).transpose) y + c x
          = σbar⁻¹ •
              (Matrix.toEuclideanLin ((A x).transpose)
                (Matrix.toEuclideanLin (A x) π) -
                Matrix.toEuclideanLin ((A x).transpose) (g x)) +
              c x := by
                simp [y, LinearMap.map_sub]
      _ = σbar⁻¹ • (-σbar • c x) + c x := by
            rw [hAπ]
            simp
      _ = 0 := by
            simp [smul_smul, hσbar.ne', mul_assoc, mul_comm, mul_left_comm]
  have hstationary :
      g x + σbar • y = Matrix.toEuclideanLin (A x) π := by
    -- The same pseudoinverse formula also solves the quadratic stationarity equation.
    calc
      g x + σbar • y
          = g x + σbar • (σbar⁻¹ • (Matrix.toEuclideanLin (A x) π - g x)) := by
              rfl
      _ = g x + (Matrix.toEuclideanLin (A x) π - g x) := by
            simp [smul_smul, hσbar.ne', mul_assoc, mul_comm, mul_left_comm]
      _ = Matrix.toEuclideanLin (A x) π := by
            simp
  have hMinMatrix :
      IsMinOn
        (equalitySmoothExactPenaltySubproblemObjective g σbar x)
        (equalitySmoothExactPenaltyFeasibleSet A c x)
        y :=
    isMinOn_of_equalitySubproblemStationary A g c σbar x π y
      hσbar hyFeasible hstationary
  have hyStage : method.stageFeasible k y := by
    -- Move the comparison direction back to the stage-feasible owner.
    simpa [c, x] using
      (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k y).2 hyFeasible
  refine ⟨y, π, hyStage, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro z hz
    have hzMatrix :
        z ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
      simpa [c, x] using
        (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k z).1 hz
    rw [isMinOn_iff] at hMinMatrix
    -- Transport the matrix-feasible minimizer statement back to the stage-feasible owner.
    simpa [g, x] using hMinMatrix z hzMatrix
  · -- Rewrite the matrix stationarity equation through the stage Jacobian owner.
    simpa [g, x, A,
      constraintJacobian_eq_constraintGradientMatrix problem method hConstraintJacobian x]
      using hstationary

/-- Helper for Chapter12 Lemma 12.7.2: every accepted Powell-Yuan steplength at a positive
nonterminated stage lies in the source backtracking interval `(0, 1]`. -/
private lemma stepSizeAt_nonneg_le_one_of_not_terminated
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hk : 1 ≤ k) (hNotTerminated : ¬ method.terminatedAt k) :
    0 ≤ method.stepSizeAt k ∧ method.stepSizeAt k ≤ 1 := by
  have hBetaBounds :
      ∀ j : ℕ, j ≤ method.acceptedInnerIndex k →
        0 ≤ method.beta k j ∧ method.beta k j ≤ 1 := by
    intro j hj
    induction j with
    | zero =>
        -- The Step-3 line search starts from the full trial step `βₖ,0 = 1`.
        constructor
        · simpa [method.beta_zero_at hk hNotTerminated]
        · simpa [method.beta_zero_at hk hNotTerminated]
    | succ j ih =>
        have hjPrev : j ≤ method.acceptedInnerIndex k := Nat.le_of_succ_le hj
        have hjLt : j < method.acceptedInnerIndex k := Nat.lt_of_succ_le hj
        rcases ih hjPrev with ⟨hPrevNonneg, hPrevLeOne⟩
        have hInterval := method.backtrackingInterval_at hk hNotTerminated hjLt
        rw [LineSearch.backtrackingInterval_iff] at hInterval
        rcases hInterval with ⟨hLower, hUpper⟩
        constructor
        · -- Positivity of `β₁` and nonnegativity of the previous trial preserve `βₖ,j+1 ≥ 0`.
          nlinarith [method.beta₁_mem.1, hPrevNonneg, hLower]
        · -- The new trial stays below `β₂ * βₖ,j`, and `β₂ < 1` keeps the whole sequence
          -- inside the initial upper bound `1`.
          nlinarith [method.beta₂_mem.2, hPrevNonneg, hPrevLeOne, hUpper]
  simpa [PowellYuanMethod.stepSizeAt_eq] using
    hBetaBounds (method.acceptedInnerIndex k) le_rfl

/-- Helper for Chapter12 Lemma 12.7.2: every live Powell-Yuan trial steplength up to the
accepted inner-loop index stays strictly positive. -/
private lemma beta_pos_of_le_acceptedInnerIndex
    (method : SmoothExactPenaltyMethod n m) {k i : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hi : i ≤ method.acceptedInnerIndex k) :
    0 < method.beta k i := by
  have hBetaPos :
      ∀ j : ℕ, j ≤ method.acceptedInnerIndex k → 0 < method.beta k j := by
    intro j hj
    induction j with
    | zero =>
        -- The Step-3 line search starts from the full trial step `βₖ,0 = 1`.
        simpa [method.beta_zero_at hk hNotTerminated]
    | succ j ih =>
        have hjPrev : j ≤ method.acceptedInnerIndex k := Nat.le_of_succ_le hj
        have hjLt : j < method.acceptedInnerIndex k := Nat.lt_of_succ_le hj
        have hPrevPos : 0 < method.beta k j := ih hjPrev
        have hInterval := method.backtrackingInterval_at hk hNotTerminated hjLt
        rw [LineSearch.backtrackingInterval_iff, Set.mem_Icc] at hInterval
        rcases hInterval with ⟨hLower, _hUpper⟩
        -- The lower backtracking factor `β₁ > 0` keeps every successor trial positive.
        nlinarith [method.beta₁_mem.1, hPrevPos, hLower]
  exact hBetaPos i hi

/-- Helper for Chapter12 Lemma 12.7.2: a scalar profile with negative derivative at `0`
eventually satisfies the Powell-Yuan sufficient-decrease test for all small positive steps. -/
private lemma smallStepSufficientDecrease_of_hasDerivAt_neg
    {φ : ℝ → ℝ} {m μ : ℝ}
    (hφ : HasDerivAt φ m 0)
    (hm_neg : m < 0)
    (hμ_pos : 0 < μ)
    (hμ_lt_one : μ < 1) :
    ∃ ε > 0, ∀ {β : ℝ}, 0 < β → β < ε →
      powellYuanSufficientDecrease φ m μ β := by
  let ψ : ℝ → ℝ := fun β ↦ φ β - (φ 0 + μ * β * m)
  have hψ : HasDerivAt ψ ((1 - μ) * m) 0 := by
    have hAffine : HasDerivAt (fun β : ℝ ↦ φ 0 + β * (μ * m)) (μ * m) 0 := by
      -- Differentiate the affine comparison profile with the expected slope `μ * m`.
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (μ * m)).const_add (φ 0))
    have hSub :
        HasDerivAt (φ - fun β : ℝ ↦ φ 0 + β * (μ * m)) (m - μ * m) 0 :=
      hφ.sub hAffine
    have hψ_eq : ψ = φ - fun β : ℝ ↦ φ 0 + β * (μ * m) := by
      funext β
      simp [ψ, mul_assoc, mul_left_comm, mul_comm]
    have hderiv_eq : (1 - μ) * m = m - μ * m := by
      ring
    rw [hψ_eq, hderiv_eq]
    exact hSub
  have hψ_neg : (1 - μ) * m < 0 := by
    nlinarith
  have hψ_zero : ψ 0 = 0 := by
    simp [ψ]
  rcases exists_posInterval_lt_zero_of_hasDerivAt_neg_zero hψ hψ_neg hψ_zero with
    ⟨ε, hε_pos, hε_neg⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro β hβ_pos hβε
  -- Reinterpret negativity of the shifted profile as the Powell-Yuan sufficient-decrease test.
  rw [powellYuanSufficientDecrease_iff]
  simpa [ψ, sub_le_iff_le_add, mul_assoc, mul_left_comm, mul_comm] using
    (hε_neg β hβ_pos hβε).le

/-- Helper for Chapter12 Lemma 12.7.2: if the accepted inner-loop index is `0`, then the
accepted Powell-Yuan steplength is the initial trial value `1`. -/
private lemma stepSizeAt_eq_one_of_acceptedInnerIndex_eq_zero
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hAcceptedZero : method.acceptedInnerIndex k = 0) :
    method.stepSizeAt k = 1 := by
  -- The accepted step is `βₖ,0`, and Step 3 always starts from the full trial step `1`.
  rw [PowellYuanMethod.stepSizeAt_eq, hAcceptedZero, method.beta_zero_at hk hNotTerminated]

/-- Helper for Chapter12 Lemma 12.7.2: once the accepted index is positive, the previous
rejected trial steplength is controlled by the accepted one through the lower backtracking
factor `β₁`. -/
private lemma predecessorTrial_le_stepSizeAt_div_beta₁
    (method : SmoothExactPenaltyMethod n m) {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hAcceptedPos : 0 < method.acceptedInnerIndex k) :
    method.beta k (method.acceptedInnerIndex k - 1) ≤ method.stepSizeAt k / method.beta₁ := by
  let j := method.acceptedInnerIndex k - 1
  have hAcceptedGeOne : 1 ≤ method.acceptedInnerIndex k := Nat.succ_le_of_lt hAcceptedPos
  have hjLt : j < method.acceptedInnerIndex k := by
    -- The predecessor index lies strictly before the positive accepted index.
    dsimp [j]
    simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (Nat.ne_of_gt hAcceptedPos)
  have hjSucc : j + 1 = method.acceptedInnerIndex k := by
    -- Reconstruct the accepted index from its predecessor.
    dsimp [j]
    exact Nat.sub_add_cancel hAcceptedGeOne
  have hInterval := method.backtrackingInterval_at hk hNotTerminated hjLt
  rw [LineSearch.backtrackingInterval_iff, Set.mem_Icc] at hInterval
  rcases hInterval with ⟨hLower, _hUpper⟩
  have hBeta₁Pos : 0 < method.beta₁ := method.beta₁_mem.1
  -- The accepted steplength is `βₖ,j+1`, so the lower backtracking inequality bounds
  -- the predecessor trial in terms of `stepSizeAt k`.
  rw [PowellYuanMethod.stepSizeAt_eq, ← hjSucc]
  exact (le_div_iff₀ hBeta₁Pos).2 <| by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hLower

/-- Helper for Chapter12 Lemma 12.7.2: along any selected tail, either the accepted inner-loop
index is eventually `0`, or one can pass to a strictly monotone subsubsequence on which every
accepted index is positive. -/
private lemma selectedTailAcceptedIndexZeroOrPositiveSubsequence
    (method : SmoothExactPenaltyMethod n m) {κ : ℕ → ℕ} :
    (∀ᶠ t in atTop, method.acceptedInnerIndex (κ t) = 0) ∨
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∀ t : ℕ, 0 < method.acceptedInnerIndex (κ (τ t)) := by
  classical
  by_cases hEventuallyZero :
      ∀ᶠ t in atTop, method.acceptedInnerIndex (κ t) = 0
  · exact Or.inl hEventuallyZero
  · have hFrequentlyPos :
        ∃ᶠ t in atTop, 0 < method.acceptedInnerIndex (κ t) := by
      -- If zero does not occur eventually, then positive accepted indices occur frequently.
      have hFrequentlyNe :
          ∃ᶠ t in atTop, method.acceptedInnerIndex (κ t) ≠ 0 := by
        simpa [Filter.Frequently] using hEventuallyZero
      exact hFrequentlyNe.mono fun t ht ↦ Nat.pos_iff_ne_zero.mpr ht
    obtain ⟨τ, hτ, hτPos⟩ := Filter.extraction_of_frequently_atTop hFrequentlyPos
    -- Extract a strictly monotone subsubsequence carrying only the positive accepted-index
    -- branch of the scalar endgame.
    exact Or.inr ⟨τ, hτ, hτPos⟩

/-- Helper for Chapter12 Lemma 12.7.2: on a selected active tail, every live Step-3 penalty
parameter `σ_(κ t,i)` agrees with the same fixed accepted value `σ̄`. -/
private lemma selectedTailSigma_eq_sigmaBar_on_liveIndices
    (method : SmoothExactPenaltyMethod n m)
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {κ : ℕ → ℕ} {σbar : ℝ}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hAcceptedSigmaTail :
      ∀ t : ℕ,
        method.sigma (κ t) (method.acceptedInnerIndex (κ t)) = σbar) :
    ∀ ⦃t i : ℕ⦄,
      i ≤ method.acceptedInnerIndex (κ t) → method.sigma (κ t) i = σbar := by
  intro t i hi
  have hk : 1 ≤ κ t := hκPos t
  have hNotTerminated : ¬ method.terminatedAt (κ t) := hNoTermination (κ t) hk
  have hLive :
      method.sigma (κ t) i = method.sigmaStart (κ t) :=
    hSigmaInnerLoop_eq_sigmaStart (κ t) hk hNotTerminated i hi
  have hAccepted :
      method.sigma (κ t) (method.acceptedInnerIndex (κ t)) = method.sigmaStart (κ t) :=
    hSigmaInnerLoop_eq_sigmaStart
      (κ t)
      hk
      hNotTerminated
      (method.acceptedInnerIndex (κ t))
      le_rfl
  -- The active inner loop keeps both the current live index and the accepted index equal to the
  -- carried stage-start penalty, so both equal the same fixed tail value `σ̄`.
  calc
    method.sigma (κ t) i = method.sigmaStart (κ t) := hLive
    _ = method.sigma (κ t) (method.acceptedInnerIndex (κ t)) := hAccepted.symm
    _ = σbar := hAcceptedSigmaTail t

/-- Helper for Chapter12 Lemma 12.7.2: the accepted Step-3 sufficient-decrease inequality on a
selected active tail rewrites to the explicit `smoothExactPenaltyTrialPath` normal form with the
fixed tail penalty `σ̄`. -/
private lemma selectedTailAcceptedSufficientDecreaseTransport
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {κ : ℕ → ℕ} {σbar : ℝ}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hAcceptedSigmaTail :
      ∀ t : ℕ,
        method.sigma (κ t) (method.acceptedInnerIndex (κ t)) = σbar) :
    ∀ t : ℕ,
      smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate (κ t))
          (method.searchDirection (κ t))
          (method.stepSizeAt (κ t))
          σbar
          1
        ≤
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate (κ t))
            (method.searchDirection (κ t))
            (method.stepSizeAt (κ t))
            σbar
            0
          + method.μ * method.stepSizeAt (κ t) *
              method.phiDerivAtZero (κ t) (method.acceptedInnerIndex (κ t)) := by
  intro t
  let k := κ t
  let i := method.acceptedInnerIndex k
  have hk : 1 ≤ k := hκPos t
  have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk
  have hDecrease := method.sufficientDecrease_at hk hNotTerminated
  have hAtOne :
      method.phi k i (method.stepSizeAt k) =
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          (method.stepSizeAt k)
          σbar
          1 := by
    -- Normalize the accepted trial evaluation `Φ(βₖ,i)` to the explicit trial-path model.
    simpa [k, i, PowellYuanMethod.stepSizeAt_eq, hAcceptedSigmaTail t] using hPhi k i 1
  have hAtZero :
      method.phi k i 0 =
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          (method.stepSizeAt k)
          σbar
          0 := by
    -- At `α = 0`, the same trial model keeps the accepted trial step only as a frozen parameter.
    simpa [k, i, PowellYuanMethod.stepSizeAt_eq, hAcceptedSigmaTail t] using hPhi k i 0
  -- Route correction: transport the accepted-step sufficient decrease directly through `hPhi`
  -- at `α = 1` and `α = 0`, rather than trying to read it from a later iterate formula.
  unfold goldsteinSufficientDecrease at hDecrease
  calc
    smoothExactPenaltyTrialPath
        problem
        pseudoinverseField
        (method.iterate k)
        (method.searchDirection k)
        (method.stepSizeAt k)
        σbar
        1
      = method.phi k i (method.stepSizeAt k) := hAtOne.symm
    _ ≤ method.phi k i 0 + method.μ * method.stepSizeAt k * method.phiDerivAtZero k i :=
      hDecrease
    _ =
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          (method.stepSizeAt k)
          σbar
          0
        + method.μ * method.stepSizeAt k * method.phiDerivAtZero k i := by
          rw [hAtZero]

/-- Helper for Chapter12 Lemma 12.7.2: on a selected active tail, the predecessor rejected
trial values rewrite through `hPhi` to the explicit `smoothExactPenaltyTrialPath` normal form
with the same fixed tail penalty `σ̄`. -/
private lemma selectedTailPredecessorTrialTransport
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    {κ : ℕ → ℕ} {σbar : ℝ}
    (hLiveSigma :
      ∀ ⦃t i : ℕ⦄,
        i ≤ method.acceptedInnerIndex (κ t) →
          method.sigma (κ t) i = σbar) :
    ∀ t : ℕ,
      let k := κ t
      let j := method.acceptedInnerIndex k - 1
      let β := method.beta k j
      method.phi k j β =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            1 ∧
        method.phi k j 0 =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            0 := by
  intro t
  let k := κ t
  let j := method.acceptedInnerIndex k - 1
  let β := method.beta k j
  have hj : j ≤ method.acceptedInnerIndex k := by
    dsimp [j]
    exact Nat.sub_le _ _
  have hSigma : method.sigma k j = σbar := by
    simpa [k, j] using hLiveSigma (t := t) (i := j) hj
  constructor
  · -- Normalize the predecessor trial value at `α = 1` through the explicit Step-3 profile.
    simpa [k, j, β, hSigma] using hPhi k j 1
  · -- The same transport at `α = 0` keeps the predecessor trial step only as a frozen
    -- parameter of the explicit profile.
    simpa [k, j, β, hSigma] using hPhi k j 0

/-- Helper for Chapter12 Lemma 12.7.2: the explicit predecessor trial profile obtained from
`hPhi` has derivative `β * Φ'(0)` at the origin of the normalized parameter `α`. -/
private lemma selectedTailPredecessorTrialHasDerivAtZero
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    {κ : ℕ → ℕ} {σbar : ℝ}
    (hLiveSigma :
      ∀ ⦃t i : ℕ⦄,
        i ≤ method.acceptedInnerIndex (κ t) →
          method.sigma (κ t) i = σbar) :
    ∀ t : ℕ,
      let k := κ t
      let j := method.acceptedInnerIndex k - 1
      let β := method.beta k j
      HasDerivAt
        (fun α : ℝ ↦
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            α)
        (β * method.phiDerivAtZero k j)
        0 := by
  intro t
  let k := κ t
  let j := method.acceptedInnerIndex k - 1
  let β := method.beta k j
  have hj : j ≤ method.acceptedInnerIndex k := by
    dsimp [j]
    exact Nat.sub_le _ _
  have hSigma : method.sigma k j = σbar := by
    simpa [k, j] using hLiveSigma (t := t) (i := j) hj
  have hProfileEq :
      (fun α : ℝ ↦ method.phi k j (α * β)) =
        fun α : ℝ ↦
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            α := by
    funext α
    simpa [k, j, β, hSigma] using hPhi k j α
  have hComposed :
      HasDerivAt
        (fun α : ℝ ↦ method.phi k j (α * β))
        (β * method.phiDerivAtZero k j)
        0 := by
    have hOuter :
        HasDerivAt (method.phi k j) (method.phiDerivAtZero k j) (0 * β) := by
      simpa using (method.phiHasDerivAtZero_at k j)
    have hInner :
        HasDerivAt (fun α : ℝ ↦ α * β) (1 * β) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const β)
    have hCompRaw :
        HasDerivAt
          ((method.phi k j) ∘ fun α : ℝ ↦ α * β)
          (method.phiDerivAtZero k j * (1 * β))
          0 := by
      exact hOuter.comp 0 hInner
    -- Differentiate the normalized predecessor profile by composing `Φₖ,j` with the scalar
    -- map `α ↦ α * β`.
    convert hCompRaw using 1
    · funext α
      simp [Function.comp]
    · ring
  -- Rewrite the composed profile through `hPhi` and the fixed tail penalty value `σ̄`.
  simpa [hProfileEq] using hComposed

/-- Helper for Chapter12 Lemma 12.7.2: if the selected base iterates and directions converge and
the predecessor trial steps tend to `0`, then the predecessor trial points converge to the same
base-point limit. -/
private lemma selectedTailPredecessorTrialPointTendsto
    (method : SmoothExactPenaltyMethod n m)
    {κ : ℕ → ℕ} {xBar dBar : Point n} {β : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβ : Tendsto β atTop (nhds (0 : ℝ))) :
    Tendsto
      (fun t : ℕ ↦ method.iterate (κ t) + β t • method.searchDirection (κ t))
      atTop
      (nhds xBar) := by
  have hPair :
      Tendsto
        (fun t : ℕ ↦ (β t, method.searchDirection (κ t)))
        atTop
        (nhds ((0 : ℝ), dBar)) := by
    exact hβ.prodMk_nhds hdTail
  have hSmul :
      Tendsto
        (fun t : ℕ ↦ β t • method.searchDirection (κ t))
        atTop
        (nhds ((0 : ℝ) • dBar)) := by
    -- The predecessor correction term vanishes because the scalar step tends to `0`.
    exact ((continuous_fst.smul continuous_snd).continuousAt.tendsto.comp hPair)
  -- Add the vanishing correction term to the selected base-point limit.
  simpa using hxTail.add hSmul

/-- Helper for Chapter12 Lemma 12.7.2: a lower singular-value bound for the equality-constraint
Jacobian controls Fletcher's multiplier estimate by the objective-gradient norm at the same base
point. -/
private lemma fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
    (problem : EqualityConstrainedProblem n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {x : Point n} {γ : ℝ}
    (hLower :
      ∀ lam : LagrangeNewtonMultiplier m,
        γ * ‖lam‖ ≤ ‖Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam‖) :
    γ *
        ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            x‖ ≤
      ‖gradient problem.objective x‖ := by
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let g : Point n := gradient problem.objective x
  let lam : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let y : Point n := Matrix.toEuclideanLin (A x * pseudoinverseField x) g
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same canonical Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix problem x]
      using hPseudoInv x
  have hImageEq :
      Matrix.toEuclideanLin (A x) lam = y := by
    -- `A(x) λ(x)` is the orthogonal projection of the objective gradient onto `range A(x)`.
    dsimp [lam, y, g]
    rw [fletcherMultiplierEstimate1023_apply, toEuclideanLin_mul_apply]
  have hAdjointDiff :
      Matrix.toEuclideanLin ((A x).transpose) (g - y) = 0 := by
    -- The Penrose identities make the residual `g - A(x) λ(x)` orthogonal to the row space.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (g - y)
          = Matrix.toEuclideanLin ((A x).transpose) g -
              Matrix.toEuclideanLin ((A x).transpose) y := by
                simp [y]
      _ = Matrix.toEuclideanLin ((A x).transpose) g -
            Matrix.toEuclideanLin ((A x).transpose * (A x * pseudoinverseField x)) g := by
              rw [toEuclideanLin_mul_apply]
      _ = 0 := by
            have hMul :
                (A x).transpose * (A x * pseudoinverseField x) = (A x).transpose := by
              calc
                (A x).transpose * (A x * pseudoinverseField x)
                    = ((A x).transpose * A x) * pseudoinverseField x := by
                        rw [Matrix.mul_assoc]
                _ = (A x).transpose := by
                      rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
            rw [hMul]
            simp
  have hDiffOrth :
      g - y ∈ (Matrix.toEuclideanLin (A x)).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases hw with ⟨z, rfl⟩
    have hDot :
        dotProduct (Matrix.toEuclideanLin (A x) z) (g - y) =
          dotProduct z (Matrix.toEuclideanLin ((A x).transpose) (g - y)) :=
      dotProduct_toEuclideanLin_eq_transpose (A x) z (g - y)
    rw [hAdjointDiff] at hDot
    rw [dotProduct_eq_inner_right] at hDot
    simpa [real_inner_comm] using hDot
  have hyRange : y ∈ (Matrix.toEuclideanLin (A x)).range := by
    refine ⟨lam, ?_⟩
    simpa [hImageEq]
  have hInnerZero : inner ℝ y (g - y) = 0 := by
    -- The projected component and the orthogonal residual form a Pythagorean decomposition.
    have hInnerZero' : inner ℝ (g - y) y = 0 :=
      Submodule.inner_left_of_mem_orthogonal hyRange hDiffOrth
    simpa [real_inner_comm] using hInnerZero'
  have hNormLe : ‖y‖ ≤ ‖g‖ := by
    have hNormSq :
        ‖g‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by
      calc
        ‖g‖ ^ (2 : ℕ) = ‖y + (g - y)‖ ^ (2 : ℕ) := by simp
        _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y (g - y) + ‖g - y‖ ^ (2 : ℕ) := by
              simpa using norm_add_sq_real y (g - y)
        _ = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
    nlinarith [sq_nonneg ‖g - y‖, norm_nonneg y, norm_nonneg g, hNormSq]
  -- Apply the lower Jacobian bound to the multiplier estimate and absorb the projected image norm
  -- into the gradient norm.
  calc
    γ * ‖fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x‖
        = γ * ‖lam‖ := by rfl
    _ ≤ ‖Matrix.toEuclideanLin (A x) lam‖ := hLower lam
    _ = ‖y‖ := by rw [hImageEq]
    _ ≤ ‖g‖ := hNormLe
    _ = ‖gradient problem.objective x‖ := by rfl

/-- Helper for Chapter12 Lemma 12.7.2: for fixed stage data, the normalized Step-3 trial path
is continuous on `[0, 1]` and differentiable on `(0, 1)`. -/
private lemma smoothExactPenaltyTrialPath_regularOnUnitInterval
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n) (β σ : ℝ) :
    let g : ℝ → ℝ := fun α : ℝ ↦
      smoothExactPenaltyTrialPath
        problem
        pseudoinverseField
        x
        d
        β
        σ
        α
    ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α : ℝ ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      x
      d
      β
      σ
      α
  have hDiff : Differentiable ℝ g := by
    -- Use the `C¹` route for the quadratic penalty term so the proof does not differentiate
    -- `‖·‖` directly.
    have hContDiff : ContDiff ℝ 1 g := by
      dsimp [g, smoothExactPenaltyTrialPath]
      simp [EqualityConstrainedProblem.constraintVector, dotProduct, EuclideanSpace.real_norm_sq_eq]
      fun_prop
    exact hContDiff.differentiable (by norm_num)
  exact ⟨hDiff.continuous.continuousOn, hDiff.differentiableOn⟩

/-- Helper for Chapter12 Lemma 12.7.2: any sequence converging in a seminormed group is
eventually contained in one fixed closed norm ball. -/
private lemma eventualNormBoundOfTendsto
    {α : Type*} [SeminormedAddCommGroup α]
    (u : ℕ → α) {uBar : α}
    (hu : Tendsto u atTop (nhds uBar)) :
    ∃ C > 0, ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ‖u t‖ ≤ C := by
  let C : ℝ := ‖uBar‖ + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have hTail : ∀ᶠ t in atTop, u t ∈ Metric.ball uBar 1 :=
    hu.eventually (Metric.ball_mem_nhds uBar zero_lt_one)
  rw [Filter.eventually_atTop] at hTail
  rcases hTail with ⟨K, hK⟩
  refine ⟨C, hC_pos, K, ?_⟩
  intro t ht
  have hDist : dist (u t) uBar < 1 := by
    simpa [Metric.mem_ball] using hK t ht
  have hNormSub : ‖u t - uBar‖ < 1 := by
    simpa [dist_eq_norm] using hDist
  have hNormLe : ‖u t‖ ≤ ‖u t - uBar‖ + ‖uBar‖ := by
    -- Rewrite `u t` as the displacement from `uBar` plus the center, then use the triangle
    -- inequality on that decomposition.
    simpa [sub_add_cancel] using (norm_add_le (u t - uBar) uBar)
  have hNormLt : ‖u t‖ < C := by
    dsimp [C]
    linarith
  exact hNormLt.le

/-- Helper for Chapter12 Lemma 12.7.2: along a selected tail and its predecessor trial points,
Fletcher's frozen endpoint multipliers are eventually controlled by one common norm bound. -/
private lemma selectedTailPredecessorEndpointMultiplierBound
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {β : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto β atTop (nhds (0 : ℝ))) :
    ∃ L : ℝ, 0 < L ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        let xTrial := method.iterate (κ t) + β t • method.searchDirection (κ t)
        ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t))‖ ≤ L ∧
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              xTrial‖ ≤ L := by
  let xTrial : ℕ → Point n := fun t : ℕ ↦
    method.iterate (κ t) + β t • method.searchDirection (κ t)
  have hTrialTail :
      Tendsto xTrial atTop (nhds xBar) := by
    -- The predecessor trial endpoint stays on the same primal accumulation tail.
    exact selectedTailPredecessorTrialPointTendsto method hxTail hdTail hβTail
  have hGradientBaseTail :
      Tendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κ t)))
        atTop
        (nhds (gradient problem.objective xBar)) := by
    -- Continuity of the objective gradient transports the selected base tail.
    exact (objectiveGradient_continuous problem hObjectiveC1).continuousAt.tendsto.comp hxTail
  have hGradientTrialTail :
      Tendsto
        (fun t : ℕ ↦ gradient problem.objective (xTrial t))
        atTop
        (nhds (gradient problem.objective xBar)) := by
    -- The same continuity controls the predecessor trial endpoints.
    exact
      (objectiveGradient_continuous problem hObjectiveC1).continuousAt.tendsto.comp
        hTrialTail
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κ t)))
        hGradientBaseTail with
    ⟨Gbase, hGbasePos, KGbase, hGbase⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ gradient problem.objective (xTrial t))
        hGradientTrialTail with
    ⟨Gtrial, hGtrialPos, KGtrial, hGtrial⟩
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] LagrangeNewtonMultiplier m →L[ℝ] Point n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (LagrangeNewtonMultiplier m →ₗ[ℝ] Point n))).trans
      LinearMap.toContinuousLinearMap
  let AField : Point n → LagrangeNewtonMultiplier m →L[ℝ] Point n := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAFieldCont : ContinuousAt AField xBar := by
    -- The Jacobian matrix field is continuous under the global `C¹` hypotheses.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (whp_constraintGradientMatrix_continuous problem hConstraintC1).continuousAt
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt AField xBar := by
    intro y₁ y₂ hEq
    have hEq' :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xBar) y₁ =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xBar) y₂ := by
      simpa [AField, matrixToCLM] using hEq
    exact hA_fullColumnRank xBar hEq'
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        (fun t : ℕ ↦ method.iterate (κ t))
        xBar
        AField
        hxTail
        hAFieldCont
        hAstar with
    ⟨γbase, hγbasePos, Kγbase, hγbase⟩
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        xTrial
        xBar
        AField
        hTrialTail
        hAFieldCont
        hAstar with
    ⟨γtrial, hγtrialPos, Kγtrial, hγtrial⟩
  let L : ℝ := Gbase / γbase + Gtrial / γtrial + 1
  have hLPos : 0 < L := by
    dsimp [L]
    positivity
  let K : ℕ := max (max KGbase KGtrial) (max Kγbase Kγtrial)
  refine ⟨L, hLPos, K, ?_⟩
  intro t ht
  have hBaseTail :
      max KGbase KGtrial ≤ t := le_trans (Nat.le_max_left _ _) ht
  have hGammaTail :
      max Kγbase Kγtrial ≤ t := le_trans (Nat.le_max_right _ _) ht
  have hKGbase : KGbase ≤ t := le_trans (Nat.le_max_left _ _) hBaseTail
  have hKGtrial : KGtrial ≤ t := le_trans (Nat.le_max_right _ _) hBaseTail
  have hKγbase : Kγbase ≤ t := le_trans (Nat.le_max_left _ _) hGammaTail
  have hKγtrial : Kγtrial ≤ t := le_trans (Nat.le_max_right _ _) hGammaTail
  have hBaseScaled :
      γbase *
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤
        ‖gradient problem.objective (method.iterate (κ t))‖ := by
    -- The base-point Jacobian lower bound controls the base-point frozen multiplier.
    refine
      fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
        problem
        pseudoinverseField
        hPseudoInv
        ?_
    intro lam
    simpa [AField, matrixToCLM] using hγbase hKγbase lam
  have hTrialScaled :
      γtrial *
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (xTrial t)‖ ≤
        ‖gradient problem.objective (xTrial t)‖ := by
    -- The same lower-bound route works at the predecessor trial endpoint.
    refine
      fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
        problem
        pseudoinverseField
        hPseudoInv
        ?_
    intro lam
    simpa [AField, matrixToCLM] using hγtrial hKγtrial lam
  have hBaseBound :
      ‖fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate (κ t))‖ ≤
        Gbase / γbase := by
    have hGradBound := hGbase hKGbase
    have hScaledLe :
        γbase *
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (method.iterate (κ t))‖ ≤
          Gbase := le_trans hBaseScaled hGradBound
    exact
      (le_div_iff₀ hγbasePos).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hScaledLe
  have hTrialBound :
      ‖fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (xTrial t)‖ ≤
        Gtrial / γtrial := by
    have hGradBound := hGtrial hKGtrial
    have hScaledLe :
        γtrial *
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (xTrial t)‖ ≤
          Gtrial := le_trans hTrialScaled hGradBound
    exact
      (le_div_iff₀ hγtrialPos).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hScaledLe
  have hBaseToL : Gbase / γbase ≤ L := by
    dsimp [L]
    have : 0 ≤ Gtrial / γtrial + 1 := by positivity
    nlinarith
  have hTrialToL : Gtrial / γtrial ≤ L := by
    dsimp [L]
    have : 0 ≤ Gbase / γbase + 1 := by positivity
    nlinarith
  -- One common tail bound now controls both frozen endpoint multipliers.
  exact ⟨le_trans hBaseBound hBaseToL, le_trans hTrialBound hTrialToL⟩

/-- Helper for Chapter12 Lemma 12.7.2: if the selected base iterates and directions converge
and the predecessor trial steps tend to `0`, then every normalized trial segment
`x_t + (α * β_t) • d_t` stays in any prescribed small neighborhood of the common base limit
`xBar` once `t` is large enough, uniformly for `α ∈ [0, 1]`. -/
private lemma selectedTailTrialSegment_eventuallyNear
    (method : SmoothExactPenaltyMethod n m)
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) - xBar‖ < ε := by
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κ t))
        hdTail with
    ⟨D, hDPos, KD, hD⟩
  let M : ℝ := max D 1
  have hMPos : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBaseTail :
      ∀ᶠ t : ℕ in atTop, method.iterate (κ t) ∈ Metric.ball xBar (ε / 2) := by
    exact hxTail.eventually (Metric.ball_mem_nhds xBar (half_pos hε))
  have hBetaTailSmall :
      ∀ᶠ t : ℕ in atTop, βTail t ∈ Metric.ball (0 : ℝ) (ε / (2 * M)) := by
    have hRadiusPos : 0 < ε / (2 * M) := by
      have hDenPos : 0 < 2 * M := by positivity
      exact div_pos hε hDenPos
    exact hβTail.eventually (Metric.ball_mem_nhds (0 : ℝ) hRadiusPos)
  rw [Filter.eventually_atTop] at hBaseTail hBetaTailSmall
  rcases hBaseTail with ⟨Kx, hKx⟩
  rcases hBetaTailSmall with ⟨Kβ, hKβ⟩
  let K : ℕ := max (max Kx Kβ) KD
  refine ⟨K, ?_⟩
  intro t ht α hα
  have hKx' : Kx ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
  have hKβ' : Kβ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
  have hKD' : KD ≤ t := le_trans (le_max_right _ _) ht
  have hBaseDist : ‖method.iterate (κ t) - xBar‖ < ε / 2 := by
    have hBall : method.iterate (κ t) ∈ Metric.ball xBar (ε / 2) := hKx t hKx'
    simpa [Metric.mem_ball, dist_eq_norm] using hBall
  have hBetaSmall : |βTail t| < ε / (2 * M) := by
    have hBall : βTail t ∈ Metric.ball (0 : ℝ) (ε / (2 * M)) := hKβ t hKβ'
    simpa [Metric.mem_ball, Real.dist_eq] using hBall
  have hDirectionLe : ‖method.searchDirection (κ t)‖ ≤ M := by
    exact le_trans (hD hKD') (le_max_left _ _)
  have hAlphaAbs : |α| ≤ 1 := by
    rcases hα with ⟨hα0, hα1⟩
    rw [abs_of_nonneg hα0]
    exact hα1
  have hCorrectionLt : ‖(α * βTail t) • method.searchDirection (κ t)‖ < ε / 2 := by
    have hCorrectionLe :
        ‖(α * βTail t) • method.searchDirection (κ t)‖ ≤ |βTail t| * M := by
      calc
        ‖(α * βTail t) • method.searchDirection (κ t)‖
            = ‖α * βTail t‖ * ‖method.searchDirection (κ t)‖ := by
                rw [norm_smul]
        _ = |α * βTail t| * ‖method.searchDirection (κ t)‖ := by
              rw [Real.norm_eq_abs]
        _ = |α| * |βTail t| * ‖method.searchDirection (κ t)‖ := by
              rw [abs_mul]
        _ ≤ 1 * |βTail t| * ‖method.searchDirection (κ t)‖ := by
              gcongr
        _ ≤ 1 * |βTail t| * M := by
              gcongr
        _ = |βTail t| * M := by ring
    have hBetaScaled : |βTail t| * M < ε / 2 := by
      have hMul := mul_lt_mul_of_pos_right hBetaSmall hMPos
      calc
        |βTail t| * M < (ε / (2 * M)) * M := hMul
        _ = ε / 2 := by
              field_simp [hMPos.ne']
    exact lt_of_le_of_lt hCorrectionLe hBetaScaled
  have hTriangle :
      ‖method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) - xBar‖ ≤
        ‖method.iterate (κ t) - xBar‖ +
          ‖(α * βTail t) • method.searchDirection (κ t)‖ := by
    -- Rewrite the segment point as the base displacement plus the correction term, then use
    -- the triangle inequality once.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_add_le
        (method.iterate (κ t) - xBar)
        ((α * βTail t) • method.searchDirection (κ t))
  linarith

/-- Helper for Chapter12 Lemma 12.7.2: each scalar equality-constraint gradient field is
continuous under the global `C¹` hypothesis on that constraint component. -/
private lemma constraintGradient_continuous
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (i : Fin m) :
    Continuous (gradient (problem.constraint i)) := by
  -- A `C¹` scalar constraint has a continuous Fréchet derivative, and the Euclidean Riesz
  -- isomorphism converts that derivative into the gradient field.
  have hGradientAux :
      Continuous
        (fun x : Point n ↦
          (InnerProductSpace.toDual ℝ (Point n)).symm
            (fderiv ℝ (problem.constraint i) x)) :=
    (InnerProductSpace.toDual ℝ (Point n)).symm.continuous.comp
      ((hConstraintC1 i).continuous_fderiv one_ne_zero)
  change
    Continuous
      (fun x : Point n ↦
        (InnerProductSpace.toDual ℝ (Point n)).symm
          (fderiv ℝ (problem.constraint i) x))
  exact hGradientAux

/-- Helper for Chapter12 Lemma 12.7.2: the objective differentiated along the scaled affine
segment `u ↦ x + (u * β) • d` has derivative `β * ⟪∇f, d⟫`. -/
private lemma objective_hasDerivAt_scaledSegmentAt
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (x d : Point n) (β s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ problem.objective (x + (u * β) • d))
      (β * inner ℝ (gradient problem.objective (x + (s * β) • d)) d)
      s := by
  have hGrad :
      HasGradientAt
        problem.objective
        (gradient problem.objective (x + (s * β) • d))
        (x + (s * β) • d) := by
    -- A `C¹` objective has the expected Euclidean gradient at every point.
    exact ((hObjectiveC1.contDiffAt).differentiableAt (by norm_num)).hasGradientAt
  have hLine :
      HasDerivAt (fun u : ℝ ↦ x + (u * β) • d) (β • d) s := by
    have hMul :
        HasDerivAt (fun u : ℝ ↦ u * β) (1 * β) s := by
      simpa using ((hasDerivAt_id' s).mul_const β)
    have hSmul :
        HasDerivAt (fun u : ℝ ↦ (u * β) • d) ((1 * β) • d) s := by
      simpa using hMul.smul_const d
    -- Differentiate the affine trace through `x` and the scaled direction `β • d`.
    simpa [one_mul] using hSmul.const_add x
  have hComp :
      HasDerivAt
        (fun u : ℝ ↦ problem.objective (x + (u * β) • d))
        (inner ℝ (gradient problem.objective (x + (s * β) • d)) (β • d))
        s := by
    -- Compose the objective with the affine segment and read off the gradient pairing.
    have hCompRaw :
        HasDerivAt
          (problem.objective ∘ fun u : ℝ ↦ x + (u * β) • d)
          (inner ℝ (gradient problem.objective (x + (s * β) • d)) (β • d))
          s := by
      exact hGrad.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hLine) (hy := rfl)
    convert hCompRaw using 1
    funext u
    rfl
  simpa [inner_smul_right, mul_comm, mul_left_comm, mul_assoc] using hComp

/-- Helper for Chapter12 Lemma 12.7.2: the `i`th scalar constraint differentiated along the
scaled affine segment `u ↦ x + (u * β) • d` has derivative `β * ⟪∇c_i, d⟫`. -/
private lemma constraintComponent_hasDerivAt_scaledSegmentAt
    (problem : EqualityConstrainedProblem n m)
    {i : Fin m}
    (hConstraintC1 : ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ problem.constraint i (x + (u * β) • d))
      (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d)
      s := by
  have hGrad :
      HasGradientAt
        (problem.constraint i)
        (gradient (problem.constraint i) (x + (s * β) • d))
        (x + (s * β) • d) := by
    -- A `C¹` scalar constraint has the expected Euclidean gradient at every point.
    exact ((hConstraintC1.contDiffAt).differentiableAt (by norm_num)).hasGradientAt
  have hLine :
      HasDerivAt (fun u : ℝ ↦ x + (u * β) • d) (β • d) s := by
    have hMul :
        HasDerivAt (fun u : ℝ ↦ u * β) (1 * β) s := by
      simpa using ((hasDerivAt_id' s).mul_const β)
    have hSmul :
        HasDerivAt (fun u : ℝ ↦ (u * β) • d) ((1 * β) • d) s := by
      simpa using hMul.smul_const d
    -- Differentiate the affine trace through `x` and the scaled direction `β • d`.
    simpa [one_mul] using hSmul.const_add x
  have hComp :
      HasDerivAt
        (fun u : ℝ ↦ problem.constraint i (x + (u * β) • d))
        (inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) (β • d))
        s := by
    -- Compose the scalar constraint with the affine segment and read off the gradient pairing.
    have hCompRaw :
        HasDerivAt
          ((problem.constraint i) ∘ fun u : ℝ ↦ x + (u * β) • d)
          (inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) (β • d))
          s := by
      exact hGrad.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hLine) (hy := rfl)
    convert hCompRaw using 1
    funext u
    rfl
  simpa [inner_smul_right, mul_comm, mul_left_comm, mul_assoc] using hComp

/-- Helper for Chapter12 Lemma 12.7.2: a finite coordinate sum differentiates by summing the
coordinate derivatives. -/
private lemma hasDerivAt_finSum
    {m : ℕ} {F : Fin m → ℝ → ℝ} {F' : Fin m → ℝ} {s : ℝ}
    (hF : ∀ i : Fin m, HasDerivAt (F i) (F' i) s) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ i : Fin m, F i u)
      (∑ i : Fin m, F' i)
      s := by
  -- Use the statement-facing `fun`-sum spelling before any outer normalization rewrites.
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hF i)

/-- Helper for Chapter12 Lemma 12.7.2: the affine-multiplier summand in the normalized
smooth exact penalty profile has the explicit product-rule derivative obtained by
differentiating each scalar constraint coordinate. -/
private lemma smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β s : ℝ)
    (lambdaX deltaLambda : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt
      (fun u : ℝ ↦
        -dotProduct
          (lambdaX + u • deltaLambda)
          (problem.constraintVector (x + (u * β) • d)))
      (-(∑ i : Fin m,
          (deltaLambda i * problem.constraint i (x + (s * β) • d) +
            (lambdaX i + s * deltaLambda i) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))))
      s := by
  -- Route correction: keep the negation inside each coordinate summand until the final
  -- `Finset.sum_neg_distrib` rewrite, rather than differentiating `fun u ↦ -(∑ ...)` directly.
  have hCoord :
      ∀ i : Fin m,
        HasDerivAt
          (fun u : ℝ ↦
            (lambdaX i + u * deltaLambda i) *
              problem.constraint i (x + (u * β) • d))
          ((deltaLambda i * problem.constraint i (x + (s * β) • d)) +
            (lambdaX i + s * deltaLambda i) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
          s := by
    intro i
    let lin : ℝ → ℝ := fun u : ℝ ↦ lambdaX i + u * deltaLambda i
    let con : ℝ → ℝ := fun u : ℝ ↦ problem.constraint i (x + (u * β) • d)
    have hLinear :
        HasDerivAt lin (deltaLambda i) s := by
      -- The multiplier interpolation is affine in the normalized parameter.
      simpa [lin, one_mul] using
        (((hasDerivAt_id' s).mul_const (deltaLambda i)).const_add (lambdaX i))
    have hConstraint :
        HasDerivAt con (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d) s := by
      -- Freeze the scalar constraint trace so `HasDerivAt.mul` sees the same spelling
      -- before and after applying the product rule.
      simpa [con] using
        (constraintComponent_hasDerivAt_scaledSegmentAt problem (hConstraintC1 i) x d β s)
    -- Differentiate the scalar product coordinatewise before summing over `Fin m`.
    have hMul :
        HasDerivAt
          (fun u : ℝ ↦ lin u * con u)
          ((deltaLambda i * problem.constraint i (x + (s * β) • d)) +
            (lambdaX i + s * deltaLambda i) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
          s := hLinear.mul hConstraint
    simpa [lin, con] using hMul
  have hSum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ i : Fin m,
            (lambdaX i + u * deltaLambda i) *
              problem.constraint i (x + (u * β) • d))
        (∑ i : Fin m,
          ((deltaLambda i * problem.constraint i (x + (s * β) • d)) +
            (lambdaX i + s * deltaLambda i) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d)))
        s := by
    exact hasDerivAt_finSum hCoord
  -- Differentiate the positive sum first, then negate the whole profile once.
  have hNeg :
      HasDerivAt
        (-fun u : ℝ ↦
          ∑ i : Fin m,
            (lambdaX i + u * deltaLambda i) *
              problem.constraint i (x + (u * β) • d))
        (-(∑ i : Fin m,
            ((deltaLambda i * problem.constraint i (x + (s * β) • d)) +
              (lambdaX i + s * deltaLambda i) *
                (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))))
        s := by
    simpa using hSum.neg
  convert hNeg using 1
  · funext u
    simp [dotProduct, EqualityConstrainedProblem.constraintVector, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]

/-- Helper for Chapter12 Lemma 12.7.2: subtracting the affine-multiplier derivatives at `α`
and at `0` isolates the endpoint-cancelled constraint increment and the explicit `β`
remainder in coordinate form. -/
private lemma smoothExactPenaltyAffineMultiplierTerm_deriv_sub_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β α : ℝ)
    (lambdaX deltaLambda : EuclideanSpace ℝ (Fin m)) :
    let h : ℝ → ℝ := fun u : ℝ ↦
      -dotProduct
        (lambdaX + u • deltaLambda)
        (problem.constraintVector (x + (u * β) • d))
    deriv h α - deriv h 0 =
      -(∑ i : Fin m,
          (deltaLambda i *
              (problem.constraint i (x + (α * β) • d) - problem.constraint i x) +
            lambdaX i *
              (β *
                (inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
                  inner ℝ (gradient (problem.constraint i) x) d)) +
            α * deltaLambda i *
              (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d))) := by
  let h : ℝ → ℝ := fun u : ℝ ↦
    -dotProduct
      (lambdaX + u • deltaLambda)
      (problem.constraintVector (x + (u * β) • d))
  let a : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i * problem.constraint i (x + (α * β) • d) +
      (lambdaX i + α * deltaLambda i) *
        (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d)
  let b : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i * problem.constraint i x +
      lambdaX i * (β * inner ℝ (gradient (problem.constraint i) x) d)
  let c : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i *
        (problem.constraint i (x + (α * β) • d) - problem.constraint i x) +
      lambdaX i *
        (β *
          (inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
            inner ℝ (gradient (problem.constraint i) x) d)) +
      α * deltaLambda i *
        (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d)
  have hAlpha :
      deriv h α = -(∑ i : Fin m, a i) := by
    -- Read off the `α`-derivative in the stable `-(∑ ...)` normal form.
    simpa [h, a] using
      (smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
        problem hConstraintC1 x d β α lambdaX deltaLambda).deriv
  have hZero :
      deriv h 0 = -(∑ i : Fin m, b i) := by
    -- The origin derivative keeps only the base-point multiplier and constraint data.
    simpa [h, b] using
      (smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
        problem hConstraintC1 x d β 0 lambdaX deltaLambda).deriv
  -- Evaluate both derivatives once, then subtract the coordinate sums and collect the
  -- endpoint-cancelled remainder term coordinatewise.
  have hDiff :
      deriv h α - deriv h 0 = -(∑ i : Fin m, c i) := by
    rw [hAlpha, hZero]
    calc
      -(∑ i : Fin m, a i) - -(∑ i : Fin m, b i)
          = -((∑ i : Fin m, a i) - ∑ i : Fin m, b i) := by
              ring
      _ = -(∑ i : Fin m, (a i - b i)) := by
            rw [Finset.sum_sub_distrib]
      _ = -(∑ i : Fin m, c i) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i _hi
            dsimp [a, b, c]
            ring
  simpa [h, c] using hDiff

/-- Helper for Chapter12 Lemma 12.7.2: the quadratic-penalty summand in the normalized smooth
exact penalty profile differentiates to `σ * β` times the coordinatewise constraint-gradient
kernel. -/
private lemma smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β σ s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + (u * β) • d)‖ ^ (2 : ℕ))
      (σ * β *
        ∑ i : Fin m,
          problem.constraint i (x + (s * β) • d) *
            inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d)
      s := by
  have hCoordSq :
      ∀ i : Fin m,
        HasDerivAt
          (fun u : ℝ ↦ (problem.constraint i (x + (u * β) • d)) ^ (2 : ℕ))
          (2 *
            problem.constraint i (x + (s * β) • d) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
          s := by
    intro i
    let con : ℝ → ℝ := fun u : ℝ ↦ problem.constraint i (x + (u * β) • d)
    have hConstraint :
        HasDerivAt con (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d) s := by
      -- Freeze the scalar constraint trace before squaring it.
      simpa [con] using
        (constraintComponent_hasDerivAt_scaledSegmentAt problem (hConstraintC1 i) x d β s)
    -- Rewrite the square as a product so the derivative stays at the scalar-coordinate level.
    have hMul :
        HasDerivAt (con * con)
          (2 *
            problem.constraint i (x + (s * β) • d) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
          s := by
      have hMulRaw :
          HasDerivAt (con * con)
            (β *
                (problem.constraint i (x + (s * β) • d) *
                    inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d) +
              β *
                (problem.constraint i (x + (s * β) • d) *
                    inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
            s := by
        simpa [con, mul_assoc, mul_left_comm, mul_comm] using
          (hConstraint.mul hConstraint)
      convert hMulRaw using 1 <;> ring
    convert hMul using 1
    funext u
    simp [con, pow_two]
  have hSum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ i : Fin m, (problem.constraint i (x + (u * β) • d)) ^ (2 : ℕ))
        (∑ i : Fin m,
          2 *
            problem.constraint i (x + (s * β) • d) *
              (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
        s := by
    -- Differentiate the coordinate-square sum directly before restoring the norm-square spelling.
    simpa using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hCoordSq i)
  have hScaled :
      HasDerivAt
        (fun u : ℝ ↦
          ((1 / 2 : ℝ) * σ) *
            ∑ i : Fin m, (problem.constraint i (x + (u * β) • d)) ^ (2 : ℕ))
        (((1 / 2 : ℝ) * σ) *
          ∑ i : Fin m,
            2 *
              problem.constraint i (x + (s * β) • d) *
                (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d))
        s := by
    -- The quadratic-penalty coefficient is a fixed scalar multiplier on the norm-square trace.
    exact hSum.const_mul ((1 / 2 : ℝ) * σ)
  -- Collapse the factor `((1 / 2) * σ) * 2` to the advertised `σ * β` kernel.
  convert hScaled using 1
  · funext u
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [EqualityConstrainedProblem.constraintVector, pow_two]
  · -- Expand both scalar factors over the finite sum and compare the terms coordinatewise.
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring

/-- Helper for Chapter12 Lemma 12.7.2: subtracting the quadratic-penalty derivatives at `α`
and at `0` leaves one explicit `σ * β` kernel difference. -/
private lemma smoothExactPenaltyQuadraticPenaltyTerm_deriv_sub_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β σ α : ℝ) :
    let q : ℝ → ℝ := fun u : ℝ ↦
      ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + (u * β) • d)‖ ^ (2 : ℕ)
    deriv q α - deriv q 0 =
      σ * β *
        ∑ i : Fin m,
          (problem.constraint i (x + (α * β) • d) *
              inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
  let q : ℝ → ℝ := fun u : ℝ ↦
    ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + (u * β) • d)‖ ^ (2 : ℕ)
  have hAlpha :
      deriv q α =
        σ * β *
          ∑ i : Fin m,
            problem.constraint i (x + (α * β) • d) *
              inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d := by
    -- Read off the derivative at `α` from the explicit norm-square calculation.
    simpa [q] using
      (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
        problem hConstraintC1 x d β σ α).deriv
  have hZero :
      deriv q 0 =
        σ * β *
          ∑ i : Fin m,
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d := by
    -- The origin derivative keeps only the base-point constraint-gradient kernel.
    simpa [q] using
      (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
        problem hConstraintC1 x d β σ 0).deriv
  let a : Fin m → ℝ := fun i : Fin m ↦
    problem.constraint i (x + (α * β) • d) *
      inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d
  let b : Fin m → ℝ := fun i : Fin m ↦
    problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d
  -- Factor out the common `σ * β` multiplier and package the remaining kernel difference as
  -- one coordinatewise sum.
  calc
    deriv q α - deriv q 0 = σ * β * ((∑ i : Fin m, a i) - ∑ i : Fin m, b i) := by
      rw [hAlpha, hZero, ← mul_sub]
    _ = σ * β * ∑ i : Fin m, (a i - b i) := by
          rw [Finset.sum_sub_distrib]
    _ = σ * β *
          ∑ i : Fin m,
            (problem.constraint i (x + (α * β) • d) *
                inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
              problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
          have hPointwise :
              ∀ i : Fin m,
                a i - b i =
                  (problem.constraint i (x + (α * β) • d) *
                      inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
                    problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
            intro i
            rfl
          simpa [hPointwise]

/-- Helper for Chapter12 Lemma 12.7.2: if one scalar constraint gradient stays uniformly
bounded along the scaled segment from `x` to `x + (α * β) • d`, then the corresponding
constraint increment is `O(|β|)`. -/
private lemma constraintComponent_increment_le_of_gradient_bound_on_segment
    (problem : EqualityConstrainedProblem n m)
    {i : Fin m}
    (hConstraintC1 : ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (β α M : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hM :
      ∀ s ∈ Set.Icc (0 : ℝ) α,
        ‖gradient (problem.constraint i) (x + (s * β) • d)‖ ≤ M) :
    |problem.constraint i (x + (α * β) • d) - problem.constraint i x| ≤
      M * ‖d‖ * |β| := by
  by_cases hα0 : α = 0
  · -- The zero-length segment has zero constraint increment.
    have hZero : ‖gradient (problem.constraint i) (x + (0 * β) • d)‖ ≤ M :=
      hM 0 (by simpa [hα0])
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) hZero
    have hRightNonneg : 0 ≤ M * ‖d‖ * |β| := by
      exact mul_nonneg (mul_nonneg hM_nonneg (norm_nonneg d)) (abs_nonneg β)
    simpa [hα0] using hRightNonneg
  have hα_nonneg : 0 ≤ α := hα.1
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
  let f : ℝ → ℝ := fun s : ℝ ↦ problem.constraint i (x + (s * β) • d)
  have hM_nonneg : 0 ≤ M := by
    have hZero : ‖gradient (problem.constraint i) (x + (0 * β) • d)‖ ≤ M :=
      hM 0 (by simpa [hα_nonneg])
    simpa using le_trans (norm_nonneg _) hZero
  have hf :
      ∀ s ∈ Set.Icc (0 : ℝ) α,
        HasDerivWithinAt
          f
          (β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d)
          (Set.Icc (0 : ℝ) α)
          s := by
    intro s hs
    -- Restrict the explicit derivative formula to the compact segment `[0, α]`.
    exact
      (constraintComponent_hasDerivAt_scaledSegmentAt
        problem
        hConstraintC1
        x
        d
        β
        s).hasDerivWithinAt
  have hBound :
      ∀ s ∈ Set.Ico (0 : ℝ) α,
        ‖β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d‖ ≤
          M * ‖d‖ * |β| := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) α := ⟨hs.1, hs.2.le⟩
    have hGradLe :=
      hM s hs'
    calc
      ‖β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d‖
          = |β| * ‖inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d‖ := by
              rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |β| * (‖gradient (problem.constraint i) (x + (s * β) • d)‖ * ‖d‖) := by
            gcongr
            exact norm_inner_le_norm _ _
      _ ≤ |β| * (M * ‖d‖) := by
            gcongr
      _ = M * ‖d‖ * |β| := by
            ring
  have hIncrement :
      ‖f α - f 0‖ ≤ (M * ‖d‖ * |β|) * (α - 0) := by
    -- Apply the one-dimensional mean-value estimate with the derivative bound frozen on
    -- `[0, α]`.
    exact
      norm_image_sub_le_of_norm_deriv_le_segment'
        (a := (0 : ℝ))
        (b := α)
        (f := f)
        (f' := fun s : ℝ ↦
          β * inner ℝ (gradient (problem.constraint i) (x + (s * β) • d)) d)
        hf
        hBound
        α
        ⟨hα_nonneg, le_rfl⟩
  calc
    |problem.constraint i (x + (α * β) • d) - problem.constraint i x|
        = ‖f α - f 0‖ := by
            simp [f]
    _ ≤ (M * ‖d‖ * |β|) * (α - 0) := hIncrement
    _ ≤ M * ‖d‖ * |β| := by
          have hBaseNonneg : 0 ≤ M * ‖d‖ * |β| := by
            exact mul_nonneg (mul_nonneg hM_nonneg (norm_nonneg d)) (abs_nonneg β)
          have hFactorLe : α - 0 ≤ 1 := by
            nlinarith [hα.2]
          calc
            (M * ‖d‖ * |β|) * (α - 0) ≤ (M * ‖d‖ * |β|) * 1 := by
              gcongr
            _ = M * ‖d‖ * |β| := by
                ring

/-- Helper for Chapter12 Lemma 12.7.2: along a selected tail, continuity of all constraint
gradients and the uniform segment-neighborhood control freeze one common bound on every
constraint gradient along every normalized trial segment. -/
private lemma selectedTailConstraintGradientBound_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ))) :
    ∃ M : ℝ, 0 < M ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
        ‖gradient (problem.constraint i)
            (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t))‖ ≤ M := by
  let Mi : Fin m → ℝ := fun i : Fin m ↦ ‖gradient (problem.constraint i) xBar‖ + 1
  have hMi_pos : ∀ i : Fin m, 0 < Mi i := by
    intro i
    dsimp [Mi]
    positivity
  have hEventuallyEach :
      ∀ i : Fin m,
        ∀ᶠ t : ℕ in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ‖gradient (problem.constraint i)
              (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t))‖ ≤
            Mi i := by
    intro i
    have hGradNhds :
        {x : Point n | gradient (problem.constraint i) x ∈
            Metric.ball (gradient (problem.constraint i) xBar) 1} ∈ nhds xBar := by
      exact
        (constraintGradient_continuous problem hConstraintC1 i).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ zero_lt_one)
    rcases Metric.mem_nhds_iff.mp hGradNhds with ⟨εi, hεi_pos, hεi⟩
    rcases
        selectedTailTrialSegment_eventuallyNear
          method
          hxTail
          hdTail
          hβTail
          hεi_pos with
      ⟨Ki, hKi⟩
    refine Filter.eventually_atTop.2 ⟨Ki, ?_⟩
    intro t ht α hα
    have hNear :
        ‖method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) - xBar‖ < εi :=
      hKi ht α hα
    have hBallPoint :
        method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) ∈
          Metric.ball xBar εi := by
      simpa [Metric.mem_ball, dist_eq_norm] using hNear
    have hBallGrad :
        gradient (problem.constraint i)
            (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t)) ∈
          Metric.ball (gradient (problem.constraint i) xBar) 1 :=
      hεi hBallPoint
    have hDistGrad :
        ‖gradient (problem.constraint i)
              (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t)) -
            gradient (problem.constraint i) xBar‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hBallGrad
    have hTriangle :
        ‖gradient (problem.constraint i)
              (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t))‖ ≤
          ‖gradient (problem.constraint i) xBar‖ +
            ‖gradient (problem.constraint i)
                (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t)) -
              gradient (problem.constraint i) xBar‖ := by
      -- Rewrite the segment gradient as the base gradient plus its deviation, then use the
      -- triangle inequality once.
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        norm_add_le
          (gradient (problem.constraint i) xBar)
          (gradient (problem.constraint i)
              (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t)) -
            gradient (problem.constraint i) xBar)
    dsimp [Mi]
    linarith
  have hEventuallyAll :
      ∀ᶠ t : ℕ in atTop, ∀ i : Fin m, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ‖gradient (problem.constraint i)
            (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t))‖ ≤
          Mi i := by
    exact Filter.eventually_all.2 fun i : Fin m ↦ hEventuallyEach i
  let M : ℝ := (∑ i : Fin m, Mi i) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hMi_le_M : ∀ i : Fin m, Mi i ≤ M := by
    intro i
    have hLeSum : Mi i ≤ ∑ j : Fin m, Mi j := by
      exact Finset.single_le_sum (fun j _ ↦ (hMi_pos j).le) (Finset.mem_univ i)
    dsimp [M]
    linarith
  rcases Filter.eventually_atTop.1 hEventuallyAll with ⟨K, hK⟩
  refine ⟨M, hM_pos, K, ?_⟩
  intro t ht α hα i
  exact le_trans (hK t ht i α hα) (hMi_le_M i)

/-- Helper for Chapter12 Lemma 12.7.2: once every component gradient is uniformly bounded on
the selected normalized segments, the whole constraint-vector increment is uniformly `O(|β|)`
along that tail. -/
private lemma selectedTailConstraintIncrement_linear_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hGradientBound :
      ∃ M : ℝ, 0 < M ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
          ‖gradient (problem.constraint i)
              (method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t))‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ‖problem.constraintVector xα - problem.constraintVector x‖ ≤ C * |βTail t| := by
  rcases hGradientBound with ⟨M, hM_pos, Kgrad, hGrad⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κ t))
        hdTail with
    ⟨D, hD_pos, KD, hD⟩
  let C : ℝ := (m : ℝ) * M * D + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  let K : ℕ := max Kgrad KD
  refine ⟨C, hC_pos, K, ?_⟩
  intro t ht α hα
  let x : Point n := method.iterate (κ t)
  let xα : Point n := x + (α * βTail t) • method.searchDirection (κ t)
  have htGrad : Kgrad ≤ t := le_trans (Nat.le_max_left _ _) ht
  have htD : KD ≤ t := le_trans (Nat.le_max_right _ _) ht
  have hDirBound : ‖method.searchDirection (κ t)‖ ≤ D := hD htD
  have hCoord :
      ∀ i : Fin m,
        |(problem.constraintVector xα - problem.constraintVector x) i| ≤
          M * D * |βTail t| := by
    intro i
    have hSegmentGrad :
        ∀ s ∈ Set.Icc (0 : ℝ) α,
          ‖gradient (problem.constraint i)
              (x + (s * βTail t) • method.searchDirection (κ t))‖ ≤ M := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hα.2⟩
      simpa [x] using hGrad htGrad s hs' i
    have hInc :
        |problem.constraint i (x + (α * βTail t) • method.searchDirection (κ t)) -
            problem.constraint i x| ≤
          M * ‖method.searchDirection (κ t)‖ * |βTail t| :=
      constraintComponent_increment_le_of_gradient_bound_on_segment
        problem
        (i := i)
        (hConstraintC1 i)
        x
        (method.searchDirection (κ t))
        (βTail t)
        α
        M
        hα
        hSegmentGrad
    have hInc' :
        |problem.constraint i (x + (α * βTail t) • method.searchDirection (κ t)) -
            problem.constraint i x| ≤
          M * D * |βTail t| := by
      have hMD :
          M * ‖method.searchDirection (κ t)‖ * |βTail t| ≤ M * D * |βTail t| := by
        gcongr
      exact le_trans hInc hMD
    simpa [x, xα, EqualityConstrainedProblem.constraintVector] using hInc'
  have hNormLe :
      ‖problem.constraintVector xα - problem.constraintVector x‖ ≤
        ∑ i : Fin m, |(problem.constraintVector xα - problem.constraintVector x) i| := by
    calc
      ‖problem.constraintVector xα - problem.constraintVector x‖
          ≤ ‖problem.constraintVector xα - problem.constraintVector x‖₁ :=
            EuclideanSpace.norm_le_l1Norm _
      _ = ∑ i : Fin m, |(problem.constraintVector xα - problem.constraintVector x) i| := by
            exact EuclideanSpace.l1Norm_eq_sum_abs _
  have hSumBound :
      ∑ i : Fin m, |(problem.constraintVector xα - problem.constraintVector x) i| ≤
        (m : ℝ) * (M * D * |βTail t|) := by
    calc
      ∑ i : Fin m, |(problem.constraintVector xα - problem.constraintVector x) i|
          ≤ ∑ i : Fin m, M * D * |βTail t| := by
              refine Finset.sum_le_sum fun i _ ↦ hCoord i
      _ = (m : ℝ) * (M * D * |βTail t|) := by
            simp [Finset.card_univ, mul_comm, mul_left_comm, mul_assoc]
  have hToC :
      (m : ℝ) * (M * D * |βTail t|) ≤ C * |βTail t| := by
    dsimp [C]
    have hβ_nonneg : 0 ≤ |βTail t| := abs_nonneg _
    nlinarith
  -- First pass to the `ℓ₁` norm, then sum the uniform coordinate bounds.
  simpa [x, xα, C] using le_trans hNormLe (le_trans hSumBound hToC)

/-- Helper for Chapter12 Lemma 12.7.2: Fletcher's multiplier estimate satisfies the normal
equation `A(x)ᵀ A(x) λ(x) = A(x)ᵀ ∇f(x)` at every base point. -/
private lemma fletcherMultiplierEstimate_normalEquation
    (problem : EqualityConstrainedProblem n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (x : Point n) :
    Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
        (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x) =
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose)
        (gradient problem.objective x) := by
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same canonical Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix
      problem x] using hPseudoInv x
  -- Rewrite the multiplier estimate through the Chapter 10 pseudoinverse formula and collapse
  -- the normal matrix once using the Penrose identity.
  calc
    Matrix.toEuclideanLin
        (((A x).transpose * A x))
        (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
        = Matrix.toEuclideanLin
            (((A x).transpose * A x) * pseudoinverseField x)
            (gradient problem.objective x) := by
              rw [fletcherMultiplierEstimate1023_apply, ← toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin ((A x).transpose) (gradient problem.objective x) := by
          rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
    _ = Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x) := by
            rfl

/-- Helper for Chapter12 Lemma 12.7.2: along any convergent primal/multiplier subsequence,
the Fletcher normal equation passes to the corresponding limit point. -/
private lemma fletcherMultiplierEstimate_normalEquation_limit
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {u : ℕ → Point n} {lam : ℕ → LagrangeNewtonMultiplier m}
    {xLim : Point n} {lamLim : LagrangeNewtonMultiplier m}
    (hu : Tendsto u atTop (nhds xLim))
    (hlam : Tendsto lam atTop (nhds lamLim))
    (hEq :
      ∀ t : ℕ,
        Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (u t)).transpose *
              problem.constraintGradientMatrix (u t))
            (lam t) =
          Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (u t)).transpose)
            (gradient problem.objective (u t))) :
    Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix xLim).transpose * problem.constraintGradientMatrix xLim)
        lamLim =
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix xLim).transpose)
        (gradient problem.objective xLim) := by
  let matrixToCLM :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonMultiplier m :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonMultiplier m))).trans
      LinearMap.toContinuousLinearMap
  let transposeMatrixToCLM :
      Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Point n →L[ℝ] LagrangeNewtonMultiplier m :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Point n →ₗ[ℝ] LagrangeNewtonMultiplier m))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hTransposeMatrixToCLMCont : Continuous transposeMatrixToCLM :=
    transposeMatrixToCLM.continuous_of_finiteDimensional
  have hConstraintMatrixCont :
      Continuous fun x : Point n ↦ problem.constraintGradientMatrix x :=
    whp_constraintGradientMatrix_continuous problem hConstraintC1
  have hAdjointMatrixCont :
      Continuous fun x : Point n ↦ (problem.constraintGradientMatrix x).transpose := by
    -- The adjoint matrix field is the continuous transpose of the Jacobian matrix field.
    simpa using hConstraintMatrixCont.matrix_transpose
  have hNormalMatrixCont :
      Continuous fun x : Point n ↦
        (problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x := by
    -- The normal matrix is the product of the continuous transpose field and the Jacobian field.
    exact hAdjointMatrixCont.matrix_mul hConstraintMatrixCont
  have hNormalCLMCont :
      Continuous fun x : Point n ↦
        matrixToCLM
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x) := by
    exact hMatrixToCLMCont.comp hNormalMatrixCont
  have hAdjointCLMCont :
      Continuous fun x : Point n ↦
        transposeMatrixToCLM ((problem.constraintGradientMatrix x).transpose) := by
    exact hTransposeMatrixToCLMCont.comp hAdjointMatrixCont
  have hGradientCont :
      Continuous fun x : Point n ↦ gradient problem.objective x :=
    objectiveGradient_continuous problem hObjectiveC1
  let leftNormalMap : Point n × LagrangeNewtonMultiplier m → LagrangeNewtonMultiplier m :=
    fun p : Point n × LagrangeNewtonMultiplier m ↦
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix p.1).transpose * problem.constraintGradientMatrix p.1)
        p.2
  have hLeftCont : Continuous leftNormalMap := by
    -- Evaluate the continuous normal-operator field on the convergent multiplier sequence.
    simpa [leftNormalMap, matrixToCLM] using
      Continuous.clm_apply (hNormalCLMCont.comp continuous_fst) continuous_snd
  let rightAdjointMap : Point n → LagrangeNewtonMultiplier m :=
    fun x : Point n ↦
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose)
        (gradient problem.objective x)
  have hRightCont : Continuous rightAdjointMap := by
    -- The right-hand side is the Jacobian-adjoint field applied to the continuous gradient.
    simpa [rightAdjointMap, transposeMatrixToCLM] using
      Continuous.clm_apply hAdjointCLMCont hGradientCont
  have hPair :
      Tendsto (fun t : ℕ ↦ (u t, lam t)) atTop (nhds (xLim, lamLim)) := by
    exact hu.prodMk_nhds hlam
  have hLeftT :
      Tendsto
        (fun t : ℕ ↦ leftNormalMap (u t, lam t))
        atTop
        (nhds
          (leftNormalMap (xLim, lamLim))) := by
    exact hLeftCont.continuousAt.tendsto.comp hPair
  have hRightT :
      Tendsto
        (fun t : ℕ ↦ rightAdjointMap (u t))
        atTop
        (nhds (rightAdjointMap xLim)) := by
    exact hRightCont.continuousAt.tendsto.comp hu
  have hEqFun :
      (fun t : ℕ ↦ leftNormalMap (u t, lam t)) =
      (fun t : ℕ ↦ rightAdjointMap (u t)) := by
    funext t
    exact hEq t
  rw [hEqFun] at hLeftT
  simpa [leftNormalMap, rightAdjointMap] using tendsto_nhds_unique hLeftT hRightT

/-- Helper for Chapter12 Lemma 12.7.2: under full column rank, the normal equation
`A(x)ᵀ A(x) λ = A(x)ᵀ ∇f(x)` has a unique multiplier solution. -/
private lemma fletcherMultiplierEstimate_normalEquation_unique
    (problem : EqualityConstrainedProblem n m)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {x : Point n} {lam₁ lam₂ : LagrangeNewtonMultiplier m}
    (hLam₁ :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
          lam₁ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x))
    (hLam₂ :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
          lam₂ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x)) :
    lam₁ = lam₂ := by
  let A : Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix x
  let diff : LagrangeNewtonMultiplier m := lam₁ - lam₂
  have hSub :
      Matrix.toEuclideanLin (A.transpose * A) diff = 0 := by
    -- Subtract the two normal equations to isolate the homogeneous kernel relation.
    calc
      Matrix.toEuclideanLin (A.transpose * A) diff
          = Matrix.toEuclideanLin (A.transpose * A) lam₁ -
              Matrix.toEuclideanLin (A.transpose * A) lam₂ := by
                simp [diff]
      _ = 0 := by rw [hLam₁, hLam₂, sub_self]
  have hAdjointZero :
      Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A diff) = 0 := by
    -- Repackage the homogeneous relation as the vanishing of `A(x)ᵀ (A(x) diff)`.
    simpa [A, diff, toEuclideanLin_mul_apply] using hSub
  have hImageZero :
      Matrix.toEuclideanLin A diff = 0 := by
    have hDotZero :
        dotProduct (Matrix.toEuclideanLin A diff) (Matrix.toEuclideanLin A diff) = 0 := by
      calc
        dotProduct (Matrix.toEuclideanLin A diff) (Matrix.toEuclideanLin A diff)
            = dotProduct diff (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A diff)) := by
                simpa using
                  dotProduct_toEuclideanLin_eq_transpose
                    A
                    diff
                    (Matrix.toEuclideanLin A diff)
        _ = 0 := by rw [hAdjointZero]; simp
    have hNormSqZero : ‖Matrix.toEuclideanLin A diff‖ ^ (2 : ℕ) = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, pow_two] using hDotZero
    have hNormZero : ‖Matrix.toEuclideanLin A diff‖ = 0 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A diff), hNormSqZero]
    exact norm_eq_zero.mp hNormZero
  have hDiffZero : diff = 0 := by
    exact hA_fullColumnRank x <| by simpa [A, diff] using hImageZero
  simpa [diff] using sub_eq_zero.mp hDiffZero

/-- Helper for Chapter12 Lemma 12.7.2: the selected predecessor endpoint-multiplier difference
tends to `0` because every convergent subsequential limit solves the same full-rank normal
equation at `xBar`. -/
private lemma selectedTailEndpointMultiplierDifference_tendsto_zero
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    (hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          let xTrial := method.iterate (κ t) + βTail t • method.searchDirection (κ t)
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤ L ∧
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                xTrial‖ ≤ L) :
    Tendsto
      (fun t : ℕ ↦
        let x := method.iterate (κ t)
        let xTrial := x + βTail t • method.searchDirection (κ t)
        fletcherMultiplierEstimate1023 problem.objective pseudoinverseField xTrial -
          fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
      atTop
      (nhds (0 : LagrangeNewtonMultiplier m)) := by
  let xBase : ℕ → Point n := fun t : ℕ ↦ method.iterate (κ t)
  let xTrial : ℕ → Point n := fun t : ℕ ↦
    xBase t + βTail t • method.searchDirection (κ t)
  let lambdaBase : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (xBase t)
  let lambdaTrial : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (xTrial t)
  let deltaLambda : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    lambdaTrial t - lambdaBase t
  have hTrialTail :
      Tendsto xTrial atTop (nhds xBar) := by
    -- The selected predecessor trial endpoints share the same primal accumulation point.
    exact selectedTailPredecessorTrialPointTendsto method hxTail hdTail hβTail
  by_contra hNot
  rcases
      frequentlyNormGe_of_not_tendsto_zero
        deltaLambda
        hNot with
    ⟨η, hη, hFreq⟩
  obtain ⟨τ, hτ, hτNorm⟩ := Filter.extraction_of_frequently_atTop hFreq
  rcases hEndpointBound with ⟨L, hLPos, Kbound, hBound⟩
  let ρ : ℕ → ℕ := fun t : ℕ ↦ τ (Kbound + t)
  have hρ : StrictMono ρ := by
    intro a b hab
    simpa [ρ, Nat.add_comm] using hτ (Nat.add_lt_add_left hab Kbound)
  have hρ_ge : ∀ t : ℕ, Kbound ≤ ρ t := by
    intro t
    simpa [ρ, Nat.add_comm] using
      (show Kbound ≤ τ (Kbound + t) from
      le_trans
        (Nat.le_add_right Kbound t)
        (self_le_of_strictMono_nat hτ (Kbound + t)))
  have hρNorm : ∀ t : ℕ, η ≤ ‖deltaLambda (ρ t)‖ := by
    intro t
    exact hτNorm (Kbound + t)
  have hBaseBoundRho : ∀ t : ℕ, ‖lambdaBase (ρ t)‖ ≤ L := by
    intro t
    simpa [xBase, xTrial, lambdaBase, ρ] using (hBound (hρ_ge t)).1
  have hTrialBoundRho : ∀ t : ℕ, ‖lambdaTrial (ρ t)‖ ≤ L := by
    intro t
    simpa [xBase, xTrial, lambdaTrial, ρ] using (hBound (hρ_ge t)).2
  have hDeltaBoundRho : ∀ t : ℕ, ‖deltaLambda (ρ t)‖ ≤ 2 * L := by
    intro t
    have hSubLe :
        ‖lambdaTrial (ρ t) - lambdaBase (ρ t)‖ ≤
          ‖lambdaTrial (ρ t)‖ + ‖lambdaBase (ρ t)‖ := by
      exact norm_sub_le _ _
    have hUpper :
        ‖lambdaTrial (ρ t)‖ + ‖lambdaBase (ρ t)‖ ≤ 2 * L := by
      linarith [hTrialBoundRho t, hBaseBoundRho t]
    exact le_trans hSubLe hUpper
  have hBaseBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ lambdaBase (ρ t)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : LagrangeNewtonMultiplier m)).2 ?_
    refine ⟨L, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hBaseBoundRho t
  have hDeltaBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ deltaLambda (ρ t)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : LagrangeNewtonMultiplier m)).2 ?_
    refine ⟨2 * L, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hDeltaBoundRho t
  obtain ⟨lambdaBaseBar, _hLambdaBaseBar, φ, hφ, hLambdaBaseTendsto⟩ :=
    tendsto_subseq_of_bounded hBaseBounded (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  have hDeltaAlongBaseBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ deltaLambda (ρ (φ t))) :=
    hDeltaBounded.subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨φ t, rfl⟩
  obtain ⟨deltaBar, _hDeltaBar, ψ, hψ, hDeltaTendsto⟩ :=
    tendsto_subseq_of_bounded hDeltaAlongBaseBounded (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let ω : ℕ → ℕ := fun t : ℕ ↦ ρ (φ (ψ t))
  have hω : StrictMono ω := hρ.comp (hφ.comp hψ)
  have hxOmega :
      Tendsto (fun t : ℕ ↦ xBase (ω t)) atTop (nhds xBar) := by
    exact hxTail.comp hω.tendsto_atTop
  have hTrialOmega :
      Tendsto (fun t : ℕ ↦ xTrial (ω t)) atTop (nhds xBar) := by
    exact hTrialTail.comp hω.tendsto_atTop
  have hLambdaBaseOmega :
      Tendsto (fun t : ℕ ↦ lambdaBase (ω t)) atTop (nhds lambdaBaseBar) := by
    -- Reuse the extracted convergent subsequence of the base endpoint multipliers.
    have hOmegaEq :
        (fun t : ℕ ↦ lambdaBase (ω t)) =
          ((fun t : ℕ ↦ lambdaBase (ρ (φ t))) ∘ ψ) := by
      funext t
      simp [ω]
    rw [hOmegaEq]
    exact hLambdaBaseTendsto.comp hψ.tendsto_atTop
  have hDeltaOmega :
      Tendsto (fun t : ℕ ↦ deltaLambda (ω t)) atTop (nhds deltaBar) := by
    -- A further bounded refinement captures the limit of the endpoint multiplier difference.
    have hOmegaEq :
        (fun t : ℕ ↦ deltaLambda (ω t)) =
          ((fun t : ℕ ↦ deltaLambda (ρ (φ t))) ∘ ψ) := by
      funext t
      simp [ω]
    rw [hOmegaEq]
    exact hDeltaTendsto
  have hLambdaTrialOmega :
      Tendsto (fun t : ℕ ↦ lambdaTrial (ω t)) atTop (nhds (lambdaBaseBar + deltaBar)) := by
    have hSum :
        Tendsto
          (fun t : ℕ ↦ deltaLambda (ω t) + lambdaBase (ω t))
          atTop
          (nhds (deltaBar + lambdaBaseBar)) := by
      exact hDeltaOmega.add hLambdaBaseOmega
    have hTrialEq :
        (fun t : ℕ ↦ lambdaTrial (ω t)) =
          (fun t : ℕ ↦ deltaLambda (ω t) + lambdaBase (ω t)) := by
      funext t
      simp [deltaLambda, ω, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]
    rw [hTrialEq]
    simpa [add_comm] using hSum
  have hBaseNormal :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xBar).transpose * problem.constraintGradientMatrix xBar)
          lambdaBaseBar =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xBar).transpose)
          (gradient problem.objective xBar) := by
    -- The base endpoint multipliers satisfy the normal equation along the convergent subsubsequence.
    refine
      fletcherMultiplierEstimate_normalEquation_limit
        problem
        hObjectiveC1
        hConstraintC1
        hxOmega
        hLambdaBaseOmega
        ?_
    intro t
    exact
      fletcherMultiplierEstimate_normalEquation
        problem
        pseudoinverseField
        hPseudoInv
        (xBase (ω t))
  have hTrialNormal :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xBar).transpose * problem.constraintGradientMatrix xBar)
          (lambdaBaseBar + deltaBar) =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xBar).transpose)
          (gradient problem.objective xBar) := by
    -- The same limit equation holds for the trial endpoints because they converge to the same
    -- primal limit point `xBar`.
    refine
      fletcherMultiplierEstimate_normalEquation_limit
        problem
        hObjectiveC1
        hConstraintC1
        hTrialOmega
        hLambdaTrialOmega
        ?_
    intro t
    exact
      fletcherMultiplierEstimate_normalEquation
        problem
        pseudoinverseField
        hPseudoInv
        (xTrial (ω t))
  have hDeltaZero : deltaBar = 0 := by
    have hUnique :
        lambdaBaseBar = lambdaBaseBar + deltaBar := by
      exact
        fletcherMultiplierEstimate_normalEquation_unique
          problem
          hA_fullColumnRank
          (x := xBar)
          (lam₁ := lambdaBaseBar)
          (lam₂ := lambdaBaseBar + deltaBar)
          hBaseNormal
          hTrialNormal
    have hShifted :
        0 = deltaBar := by
      simpa using congrArg (fun z : LagrangeNewtonMultiplier m ↦ z - lambdaBaseBar) hUnique
    simpa using hShifted.symm
  have hDeltaOmegaZero :
      Tendsto (fun t : ℕ ↦ deltaLambda (ω t)) atTop (nhds (0 : LagrangeNewtonMultiplier m)) := by
    simpa [hDeltaZero] using hDeltaOmega
  have hEventuallySmall :
      ∀ᶠ t : ℕ in atTop, ‖deltaLambda (ω t)‖ < η := by
    filter_upwards [hDeltaOmegaZero.eventually (Metric.ball_mem_nhds _ hη)] with t ht
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  have hEventuallyFalse : ∀ᶠ t : ℕ in atTop, False := by
    filter_upwards [hEventuallySmall] with t ht
    have hLower : η ≤ ‖deltaLambda (ω t)‖ := by
      exact hρNorm (φ (ψ t))
    linarith
  have : False := by
    rw [Filter.eventually_atTop] at hEventuallyFalse
    rcases hEventuallyFalse with ⟨K, hK⟩
    exact hK K le_rfl
  exact this.elim

/-- Helper for Chapter12 Lemma 12.7.2: once the predecessor endpoint-multiplier difference tends
to `0`, it is eventually bounded by any prescribed `ε > 0`. -/
private lemma selectedTailEndpointMultiplierDifference_small_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    (hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          let xTrial := method.iterate (κ t) + βTail t • method.searchDirection (κ t)
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤ L ∧
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                xTrial‖ ≤ L) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        let x := method.iterate (κ t)
        let xTrial := x + βTail t • method.searchDirection (κ t)
        ‖fletcherMultiplierEstimate1023 problem.objective pseudoinverseField xTrial -
            fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x‖ ≤ ε := by
  have hTendsto :
      Tendsto
        (fun t : ℕ ↦
          let x := method.iterate (κ t)
          let xTrial := x + βTail t • method.searchDirection (κ t)
          fletcherMultiplierEstimate1023 problem.objective pseudoinverseField xTrial -
            fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
        atTop
        (nhds (0 : LagrangeNewtonMultiplier m)) :=
    selectedTailEndpointMultiplierDifference_tendsto_zero
      problem
      method
      hObjectiveC1
      hConstraintC1
      pseudoinverseField
      hPseudoInv
      hA_fullColumnRank
      hxTail
      hdTail
      hβTail
      hEndpointBound
  intro ε hε
  have hEventually :
      ∀ᶠ t : ℕ in atTop,
        let x := method.iterate (κ t)
        let xTrial := x + βTail t • method.searchDirection (κ t)
        ‖fletcherMultiplierEstimate1023 problem.objective pseudoinverseField xTrial -
            fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x‖ < ε := by
    filter_upwards [hTendsto.eventually (Metric.ball_mem_nhds _ hε)] with t ht
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  rw [Filter.eventually_atTop] at hEventually
  rcases hEventually with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro t ht
  exact (hK t ht).le

/-- Helper for Chapter12 Lemma 12.7.2: the non-objective derivative branch along the normalized
trial path is the sum of the affine multiplier variation and the quadratic penalty variation. -/
private def smoothExactPenaltyNonobjectiveBranch
    (problem : EqualityConstrainedProblem n m)
    (x d : Point n) (β σ α : ℝ)
    (lambdaX deltaLambda : LagrangeNewtonMultiplier m) : ℝ :=
  (-(∑ i : Fin m,
      (deltaLambda i * (problem.constraint i (x + (α * β) • d) - problem.constraint i x) +
        lambdaX i *
          (β *
            (inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
              inner ℝ (gradient (problem.constraint i) x) d)) +
        α * deltaLambda i *
          (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d)))) +
    σ * β *
      ∑ i : Fin m,
        ((problem.constraint i (x + (α * β) • d) *
            inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
          problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d))

/-- Helper for Chapter12 Lemma 12.7.2: the full derivative-deviation formula for the normalized
smooth exact penalty trial path splits into the objective branch and the non-objective branch. -/
private def smoothExactPenaltyTrialPathDerivativeDeviation
    (problem : EqualityConstrainedProblem n m)
    (x d : Point n) (β σ α : ℝ)
    (lambdaX deltaLambda : LagrangeNewtonMultiplier m) : ℝ :=
  β *
      (inner ℝ (gradient problem.objective (x + (α * β) • d)) d -
        inner ℝ (gradient problem.objective x) d) +
    smoothExactPenaltyNonobjectiveBranch problem x d β σ α lambdaX deltaLambda

/-- Helper for Chapter12 Lemma 12.7.2: differentiating the normalized smooth exact penalty trial
path at `α` and at `0` leaves one objective branch, one affine multiplier branch, and one
quadratic penalty branch in explicit coordinate form. -/
private lemma smoothExactPenaltyTrialPath_deriv_sub_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n) (β σ α : ℝ) :
    let lambdaX := fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
    let deltaLambda :=
      fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + β • d) - lambdaX
    deriv
        (fun u : ℝ ↦
          smoothExactPenaltyTrialPath problem pseudoinverseField x d β σ u)
        α -
    deriv
        (fun u : ℝ ↦
          smoothExactPenaltyTrialPath problem pseudoinverseField x d β σ u)
        0 =
      smoothExactPenaltyTrialPathDerivativeDeviation
        problem x d β σ α lambdaX deltaLambda := by
  let xTrial : Point n := x + β • d
  let lambdaX : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let deltaLambda : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField xTrial - lambdaX
  let g : ℝ → ℝ := fun u : ℝ ↦
    smoothExactPenaltyTrialPath problem pseudoinverseField x d β σ u
  let obj : ℝ → ℝ := fun u : ℝ ↦
    problem.objective (x + (u * β) • d)
  let aff : ℝ → ℝ := fun u : ℝ ↦
    -dotProduct (lambdaX + u • deltaLambda) (problem.constraintVector (x + (u * β) • d))
  let quad : ℝ → ℝ := fun u : ℝ ↦
    ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + (u * β) • d)‖ ^ (2 : ℕ)
  have hObjAlpha :
      deriv obj α =
        β * inner ℝ (gradient problem.objective (x + (α * β) • d)) d := by
    -- Read off the objective derivative at the interior point `α`.
    simpa [obj] using
      (objective_hasDerivAt_scaledSegmentAt problem hObjectiveC1 x d β α).deriv
  have hObjZero :
      deriv obj 0 =
        β * inner ℝ (gradient problem.objective x) d := by
    -- The origin derivative uses the base-point objective gradient.
    simpa [obj] using
      (objective_hasDerivAt_scaledSegmentAt problem hObjectiveC1 x d β 0).deriv
  have hAffAlpha :
      deriv aff α =
        -(∑ i : Fin m,
            (deltaLambda i * problem.constraint i (x + (α * β) • d) +
              (lambdaX i + α * deltaLambda i) *
                (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d))) := by
    simpa [aff] using
      (smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
        problem hConstraintC1 x d β α lambdaX deltaLambda).deriv
  have hAffZero :
      deriv aff 0 =
        -(∑ i : Fin m,
            (deltaLambda i * problem.constraint i x +
              lambdaX i * (β * inner ℝ (gradient (problem.constraint i) x) d))) := by
    simpa [aff] using
      (smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
        problem hConstraintC1 x d β 0 lambdaX deltaLambda).deriv
  have hQuadAlpha :
      deriv quad α =
        σ * β *
          ∑ i : Fin m,
            (problem.constraint i (x + (α * β) • d) *
              inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d) := by
    simpa [quad] using
      (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
        problem hConstraintC1 x d β σ α).deriv
  have hQuadZero :
      deriv quad 0 =
        σ * β * ∑ i : Fin m, (problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
    simpa [quad] using
      (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
        problem hConstraintC1 x d β σ 0).deriv
  have hAffDiff :
      deriv aff α - deriv aff 0 =
        -(∑ i : Fin m,
            (deltaLambda i *
                (problem.constraint i (x + (α * β) • d) - problem.constraint i x) +
              lambdaX i *
                (β *
                  (inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
                    inner ℝ (gradient (problem.constraint i) x) d)) +
              α * deltaLambda i *
                (β * inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d))) := by
    -- Normalize the affine-multiplier branch once so the closing lemma does not reopen it.
    simpa [aff] using
      (smoothExactPenaltyAffineMultiplierTerm_deriv_sub_zero_eq
        problem hConstraintC1 x d β α lambdaX deltaLambda)
  have hQuadDiff :
      deriv quad α - deriv quad 0 =
        σ * β *
          ∑ i : Fin m,
            (problem.constraint i (x + (α * β) • d) *
                inner ℝ (gradient (problem.constraint i) (x + (α * β) • d)) d -
              problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
    -- The quadratic penalty branch already comes with the needed derivative-difference normal
    -- form.
    simpa [quad] using
      (smoothExactPenaltyQuadraticPenaltyTerm_deriv_sub_zero_eq
        problem hConstraintC1 x d β σ α)
  have hSplitEq :
      g = obj + (aff + quad) := by
    funext u
    dsimp [g, obj, aff, quad]
    rw [smoothExactPenaltyTrialPath_eq]
    dsimp [xTrial, lambdaX, deltaLambda]
    ring
  have hDerivAlpha :
      deriv g α =
        deriv obj α + deriv aff α + deriv quad α := by
    -- Unfold the trial path once into objective, affine, and quadratic pieces.
    rw [hSplitEq]
    have hRaw :=
      ((objective_hasDerivAt_scaledSegmentAt problem hObjectiveC1 x d β α).add
        ((smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
            problem hConstraintC1 x d β α lambdaX deltaLambda).add
          (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
            problem hConstraintC1 x d β σ α))).deriv
    rw [hObjAlpha, hAffAlpha, hQuadAlpha]
    simpa [obj, aff, quad, add_assoc] using hRaw
  have hDerivZero :
      deriv g 0 =
        deriv obj 0 + deriv aff 0 + deriv quad 0 := by
    -- The same splitting applies at the origin.
    rw [hSplitEq]
    have hRaw :=
      ((objective_hasDerivAt_scaledSegmentAt problem hObjectiveC1 x d β 0).add
        ((smoothExactPenaltyAffineMultiplierTerm_hasDerivAt
            problem hConstraintC1 x d β 0 lambdaX deltaLambda).add
          (smoothExactPenaltyQuadraticPenaltyTerm_hasDerivAt
            problem hConstraintC1 x d β σ 0))).deriv
    rw [hObjZero, hAffZero, hQuadZero]
    simpa [obj, aff, quad, add_assoc] using hRaw
  -- Assemble the three branchwise derivative differences into the advertised normal form.
  calc
    deriv g α - deriv g 0
        = (deriv obj α - deriv obj 0) + (deriv aff α - deriv aff 0) +
            (deriv quad α - deriv quad 0) := by
              rw [hDerivAlpha, hDerivZero]
              ring
    _ =
        smoothExactPenaltyTrialPathDerivativeDeviation
          problem x d β σ α lambdaX deltaLambda := by
          rw [hObjAlpha, hObjZero, hAffDiff, hQuadDiff]
          dsimp [smoothExactPenaltyTrialPathDerivativeDeviation,
            smoothExactPenaltyNonobjectiveBranch]
          ring

/-- Helper for Chapter12 Lemma 12.7.2: continuity of the objective and constraint gradients at
the cluster point `xBar` makes the gradient variation uniformly small on every normalized trial
segment near `xBar`. -/
private lemma selectedTailSegmentGradientDifference_small_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {κ : ℕ → ℕ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ))) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ‖gradient problem.objective xα - gradient problem.objective x‖ ≤ ε ∧
          ∀ i : Fin m,
            ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ ε := by
  intro ε hε
  have hHalfPos : 0 < ε / 2 := half_pos hε
  have hObjectiveNhds :
      {x : Point n | gradient problem.objective x ∈
          Metric.ball (gradient problem.objective xBar) (ε / 2)} ∈ nhds xBar := by
    exact
      (objectiveGradient_continuous problem hObjectiveC1).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hHalfPos)
  rcases Metric.mem_nhds_iff.mp hObjectiveNhds with ⟨δobj, hδobj_pos, hδobj⟩
  have hObjectiveBase :
      ∀ᶠ t : ℕ in atTop, method.iterate (κ t) ∈ Metric.ball xBar δobj :=
    hxTail.eventually (Metric.ball_mem_nhds xBar hδobj_pos)
  rw [Filter.eventually_atTop] at hObjectiveBase
  rcases hObjectiveBase with ⟨KobjBase, hKobjBase⟩
  rcases
      selectedTailTrialSegment_eventuallyNear
        method
        hxTail
        hdTail
        hβTail
        hδobj_pos with
    ⟨KobjSeg, hKobjSeg⟩
  let Kobj : ℕ := max KobjBase KobjSeg
  have hEventuallyObjective :
      ∀ᶠ t : ℕ in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ‖gradient problem.objective xα - gradient problem.objective x‖ ≤ ε := by
    refine Filter.eventually_atTop.2 ⟨Kobj, ?_⟩
    intro t ht α hα
    let x : Point n := method.iterate (κ t)
    let xα : Point n := x + (α * βTail t) • method.searchDirection (κ t)
    have hKobjBase' : KobjBase ≤ t := le_trans (Nat.le_max_left _ _) ht
    have hKobjSeg' : KobjSeg ≤ t := le_trans (Nat.le_max_right _ _) ht
    have hBaseBall : x ∈ Metric.ball xBar δobj := by
      exact hKobjBase t hKobjBase'
    have hSegNear : ‖xα - xBar‖ < δobj := by
      simpa [x, xα] using hKobjSeg hKobjSeg' α hα
    have hObjXα :
        gradient problem.objective xα ∈
          Metric.ball (gradient problem.objective xBar) (ε / 2) := by
      exact hδobj (by simpa [Metric.mem_ball, dist_eq_norm] using hSegNear)
    have hObjX :
        gradient problem.objective x ∈
          Metric.ball (gradient problem.objective xBar) (ε / 2) := by
      exact hδobj hBaseBall
    have hObjXαNorm :
        ‖gradient problem.objective xα - gradient problem.objective xBar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hObjXα
    have hObjXNorm :
        ‖gradient problem.objective x - gradient problem.objective xBar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hObjX
    have hTriangle :
        ‖gradient problem.objective xα - gradient problem.objective x‖ ≤
          ‖gradient problem.objective xα - gradient problem.objective xBar‖ +
            ‖gradient problem.objective x - gradient problem.objective xBar‖ := by
      -- Compare both gradients to the common limit gradient at `xBar`.
      simpa [dist_eq_norm, dist_comm] using
        dist_triangle_right
          (gradient problem.objective xα)
          (gradient problem.objective x)
          (gradient problem.objective xBar)
    linarith
  have hEventuallyConstraintEach :
      ∀ i : Fin m,
        ∀ᶠ t : ℕ in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let x := method.iterate (κ t)
          let xα := x + (α * βTail t) • method.searchDirection (κ t)
          ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ ε := by
    intro i
    have hConstraintNhds :
        {x : Point n | gradient (problem.constraint i) x ∈
            Metric.ball (gradient (problem.constraint i) xBar) (ε / 2)} ∈ nhds xBar := by
      exact
        (constraintGradient_continuous problem hConstraintC1 i).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hHalfPos)
    rcases Metric.mem_nhds_iff.mp hConstraintNhds with ⟨δi, hδi_pos, hδi⟩
    have hConstraintBase :
        ∀ᶠ t : ℕ in atTop, method.iterate (κ t) ∈ Metric.ball xBar δi :=
      hxTail.eventually (Metric.ball_mem_nhds xBar hδi_pos)
    rw [Filter.eventually_atTop] at hConstraintBase
    rcases hConstraintBase with ⟨Kbase, hKbase⟩
    rcases
        selectedTailTrialSegment_eventuallyNear
          method
          hxTail
          hdTail
          hβTail
          hδi_pos with
      ⟨Kseg, hKseg⟩
    let Ki : ℕ := max Kbase Kseg
    refine Filter.eventually_atTop.2 ⟨Ki, ?_⟩
    intro t ht α hα
    let x : Point n := method.iterate (κ t)
    let xα : Point n := x + (α * βTail t) • method.searchDirection (κ t)
    have hKbase' : Kbase ≤ t := le_trans (Nat.le_max_left _ _) ht
    have hKseg' : Kseg ≤ t := le_trans (Nat.le_max_right _ _) ht
    have hBaseBall : x ∈ Metric.ball xBar δi := by
      exact hKbase t hKbase'
    have hSegNear : ‖xα - xBar‖ < δi := by
      simpa [x, xα] using hKseg hKseg' α hα
    have hGradXα :
        gradient (problem.constraint i) xα ∈
          Metric.ball (gradient (problem.constraint i) xBar) (ε / 2) := by
      exact hδi (by simpa [Metric.mem_ball, dist_eq_norm] using hSegNear)
    have hGradX :
        gradient (problem.constraint i) x ∈
          Metric.ball (gradient (problem.constraint i) xBar) (ε / 2) := by
      exact hδi hBaseBall
    have hGradXαNorm :
        ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) xBar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hGradXα
    have hGradXNorm :
        ‖gradient (problem.constraint i) x - gradient (problem.constraint i) xBar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hGradX
    have hTriangle :
        ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤
          ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) xBar‖ +
            ‖gradient (problem.constraint i) x - gradient (problem.constraint i) xBar‖ := by
      -- The same triangle-inequality comparison works componentwise for the constraint gradients.
      simpa [dist_eq_norm, dist_comm] using
        dist_triangle_right
          (gradient (problem.constraint i) xα)
          (gradient (problem.constraint i) x)
          (gradient (problem.constraint i) xBar)
    linarith
  have hEventuallyConstraintAll' :
      ∀ᶠ t : ℕ in atTop, ∀ i : Fin m, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ ε := by
    exact Filter.eventually_all.2 fun i : Fin m ↦ hEventuallyConstraintEach i
  have hEventuallyConstraintAll :
      ∀ᶠ t : ℕ in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ∀ i : Fin m,
          ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ ε :=
    hEventuallyConstraintAll'.mono <| by
      intro t ht
      exact fun α hα i ↦ ht i α hα
  have hEventuallyAll :
      ∀ᶠ t : ℕ in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let x := method.iterate (κ t)
        let xα := x + (α * βTail t) • method.searchDirection (κ t)
        ‖gradient problem.objective xα - gradient problem.objective x‖ ≤ ε ∧
          ∀ i : Fin m,
            ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ ε := by
    filter_upwards [hEventuallyObjective, hEventuallyConstraintAll] with t hObj hConstr α hα
    exact ⟨hObj α hα, hConstr α hα⟩
  rw [Filter.eventually_atTop] at hEventuallyAll
  rcases hEventuallyAll with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro t ht α hα
  simpa using hK t ht α hα

/-- Helper for Chapter12 Lemma 12.7.2: the base constraint vector along the selected tail is
eventually trapped in one fixed norm ball around the cluster-point value. -/
private lemma selectedTailConstraintValueBound_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {κ : ℕ → ℕ} {xBar : Point n}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar)) :
    ∃ Bc : ℝ, 0 < Bc ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        ‖problem.constraintVector (method.iterate (κ t))‖ ≤ Bc := by
  have hConstraintVectorCont : Continuous problem.constraintVector := by
    -- The vector-valued constraint owner is continuous because each scalar component is `C¹`.
    have hCoordContinuous :
        Continuous (fun x : Point n ↦ fun i : Fin m ↦ problem.constraint i x) :=
      continuous_pi fun i ↦ (hConstraintC1 i).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hCoordContinuous
  have hConstraintVectorTail :
      Tendsto
        (fun t : ℕ ↦ problem.constraintVector (method.iterate (κ t)))
        atTop
        (nhds (problem.constraintVector xBar)) := by
    exact hConstraintVectorCont.continuousAt.tendsto.comp hxTail
  -- Convert convergence of the constraint vector into one eventual fixed norm bound.
  simpa using
    eventualNormBoundOfTendsto
      (fun t : ℕ ↦ problem.constraintVector (method.iterate (κ t)))
      hConstraintVectorTail

/-- Helper for Chapter12 Lemma 12.7.2: after freezing one common tail for the endpoint
multiplier variation, the constraint-value bound, and the segment gradient variation, the whole
non-objective derivative branch is eventually at most `ε * β_t`. -/
private lemma quad1ScaledBudgetBound
    (m : ℕ) {σbar C M D β ε Aβ betaRadius quad1 : ℝ}
    (hAβ : Aβ = |σbar| * ((m : ℝ) * C * M * D) + 1)
    (hBetaRadius : betaRadius = (ε / 3) / Aβ)
    (hAβ_pos : 0 < Aβ)
    (hβ_nonneg : 0 ≤ β)
    (hβ_small : β < betaRadius)
    (hQuad1Scaled :
      |σbar * β * quad1| ≤ |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ)) :
    |σbar * β * quad1| ≤ (ε / 3) * β := by
  have hCoeffLe : |σbar| * ((m : ℝ) * C * M * D) ≤ Aβ := by
    rw [hAβ]
    exact le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)
  have hβsq : β ^ (2 : ℕ) ≤ betaRadius * β := by
    calc
      β ^ (2 : ℕ) = β * β := by ring
      _ ≤ betaRadius * β := by
            exact mul_le_mul_of_nonneg_right hβ_small.le hβ_nonneg
  have hLe : |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ) ≤ Aβ * (betaRadius * β) := by
    have hβsq_nonneg : 0 ≤ β ^ (2 : ℕ) := by
      positivity
    have hScaleCoeff :
        |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ) ≤ Aβ * β ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_right hCoeffLe hβsq_nonneg
    have hScaleBeta : Aβ * β ^ (2 : ℕ) ≤ Aβ * (betaRadius * β) := by
      exact mul_le_mul_of_nonneg_left hβsq hAβ_pos.le
    exact le_trans hScaleCoeff hScaleBeta
  have hEq : Aβ * betaRadius = ε / 3 := by
    rw [hBetaRadius]
    calc
      Aβ * ((ε / 3) / Aβ) = Aβ * ((ε / 3) * Aβ⁻¹) := by rw [div_eq_mul_inv]
      _ = (Aβ * Aβ⁻¹) * (ε / 3) := by ring
      _ = 1 * (ε / 3) := by rw [mul_inv_cancel₀ hAβ_pos.ne']
      _ = ε / 3 := by ring
  calc
    |σbar * β * quad1| ≤ |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ) := hQuad1Scaled
    _ ≤ Aβ * (betaRadius * β) := hLe
    _ = (Aβ * betaRadius) * β := by ring
    _ = (ε / 3) * β := by rw [hEq]

/-- Helper for Chapter12 Lemma 12.7.2: once the endpoint-multiplier and
constraint-increment budgets share the same one-third envelope, the two affine pieces fit
inside `(ε / 3) * β`. -/
private lemma deltaGroupBudgetBound
    {m : ℕ} {β etaδ C M D ε affine1 affine3 : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hDeltaBudget :
      etaδ * ((m : ℝ) * C + (m : ℝ) * M * D) ≤ ε / 3)
    (hAffine1Bound : |affine1| ≤ etaδ * ((m : ℝ) * C * β))
    (hAffine3Bound : |affine3| ≤ β * ((m : ℝ) * etaδ * M * D)) :
    |affine1| + |affine3| ≤ (ε / 3) * β := by
  -- Scale the common one-third budget by `β` and absorb the two affine contributions.
  nlinarith

/-- Helper for Chapter12 Lemma 12.7.2: once the gradient-variation and quadratic remainder
share the same one-third envelope, the two gradient-group terms fit inside `(ε / 3) * β`. -/
private lemma gradGroupBudgetBound
    {m : ℕ} {β etaGrad L Bc D σbar ε affine2 quad2 : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hGradBudget :
      etaGrad * ((m : ℝ) * L * D + |σbar| * (m : ℝ) * Bc * D) ≤ ε / 3)
    (hAffine2Bound : |affine2| ≤ β * ((m : ℝ) * L * etaGrad * D))
    (hQuad2Scaled : |σbar * β * quad2| ≤ β * (|σbar| * (m : ℝ) * Bc * etaGrad * D)) :
    |affine2| + |σbar * β * quad2| ≤ (ε / 3) * β := by
  -- The common gradient budget controls both the affine variation and the quadratic remainder.
  nlinarith

/-- Helper for Chapter12 Lemma 12.7.2: the three one-third budgets imply the full
`ε * β` bound for the penalty branch. -/
private lemma combinePenaltyBranchBudgets
    {affineBranch quadraticBranch affine1 affine2 affine3 quad1 quad2 σbar β ε : ℝ}
    (hBudget :
      |affineBranch + quadraticBranch| ≤
        (|affine1| + |affine2| + |affine3|) +
          (|σbar * β * quad1| + |σbar * β * quad2|))
    (hDeltaGroup : |affine1| + |affine3| ≤ (ε / 3) * β)
    (hGradGroup : |affine2| + |σbar * β * quad2| ≤ (ε / 3) * β)
    (hBetaGroup : |σbar * β * quad1| ≤ (ε / 3) * β) :
    |affineBranch + quadraticBranch| ≤ ε * β := by
  nlinarith

/-- Helper for Chapter12 Lemma 12.7.2: the explicit non-objective penalty branch along the
`t`-th trial segment at interpolation parameter `α`. -/
private def selectedTailPenaltyBranchValue
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (κ : ℕ → ℕ) (σbar : ℝ) (βTail : ℕ → ℝ) (t : ℕ) (α : ℝ) : ℝ :=
  let x := method.iterate (κ t)
  let d := method.searchDirection (κ t)
  let β := βTail t
  let lambdaX := fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let deltaLambda :=
    fletcherMultiplierEstimate1023
        problem.objective
        pseudoinverseField
        (x + β • d) - lambdaX
  smoothExactPenaltyNonobjectiveBranch problem x d β σbar α lambdaX deltaLambda

/-- Helper for Chapter12 Lemma 12.7.2: after freezing one common tail for the endpoint
multiplier variation, the constraint-value bound, and the segment gradient variation, the whole
non-objective derivative branch is eventually at most `ε * β_t`. -/
private lemma selectedTailPenaltyBranchBudget_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {σbar : ℝ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    (hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          let xTrial := method.iterate (κ t) + βTail t • method.searchDirection (κ t)
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤ L ∧
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                xTrial‖ ≤ L)
    (hβPos : ∀ᶠ t : ℕ in atTop, 0 < βTail t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      selectedTailPenaltyBranchValue
          problem method pseudoinverseField κ σbar βTail t α ≤
        ε * βTail t := by
  rcases
      selectedTailConstraintGradientBound_eventually
        problem
        method
        hConstraintC1
        hxTail
        hdTail
        hβTail with
    ⟨M, hM_pos, Kgrad, hGrad⟩
  rcases
      selectedTailConstraintIncrement_linear_eventually
        problem
        method
        hConstraintC1
        (xBar := xBar)
        hdTail
        ⟨M, hM_pos, Kgrad, hGrad⟩ with
    ⟨C, hC_pos, KC, hInc⟩
  rcases
      selectedTailConstraintValueBound_eventually
        problem
        method
        hConstraintC1
        (κ := κ)
        (xBar := xBar)
        hxTail with
    ⟨Bc, hBc_pos, KBc, hBc⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κ t))
        hdTail with
    ⟨D, hD_pos, KD, hD⟩
  have hEndpointBound' := hEndpointBound
  rcases hEndpointBound with ⟨L, hL_pos, KL, hL⟩
  rw [Filter.eventually_atTop] at hβPos
  rcases hβPos with ⟨KβPos, hKβPos⟩
  let Aδ : ℝ := (m : ℝ) * C + (m : ℝ) * M * D + 1
  let Agrad : ℝ := (m : ℝ) * L * D + |σbar| * (m : ℝ) * Bc * D + 1
  let Aβ : ℝ := |σbar| * (m : ℝ) * C * M * D + 1
  have hAδ_pos : 0 < Aδ := by
    dsimp [Aδ]
    positivity
  have hAgrad_pos : 0 < Agrad := by
    dsimp [Agrad]
    positivity
  have hAβ_pos : 0 < Aβ := by
    dsimp [Aβ]
    positivity
  let etaδ : ℝ := (ε / 3) / Aδ
  let etaGrad : ℝ := (ε / 3) / Agrad
  let betaRadius : ℝ := (ε / 3) / Aβ
  have hEtaδ_pos : 0 < etaδ := by
    dsimp [etaδ]
    positivity
  have hEtaGrad_pos : 0 < etaGrad := by
    dsimp [etaGrad]
    positivity
  have hBetaRadius_pos : 0 < betaRadius := by
    dsimp [betaRadius]
    positivity
  rcases
      selectedTailEndpointMultiplierDifference_small_eventually
        problem
        method
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        hxTail
        hdTail
        hβTail
        hEndpointBound'
        hEtaδ_pos with
    ⟨Kδ, hKδ⟩
  rcases
      selectedTailSegmentGradientDifference_small_eventually
        problem
        method
        hObjectiveC1
        hConstraintC1
        hxTail
        hdTail
        hβTail
        hEtaGrad_pos with
    ⟨KgradDiff, hKgradDiff⟩
  have hBetaSmall :
      ∀ᶠ t : ℕ in atTop, βTail t ∈ Metric.ball (0 : ℝ) betaRadius :=
    hβTail.eventually (Metric.ball_mem_nhds (0 : ℝ) hBetaRadius_pos)
  rw [Filter.eventually_atTop] at hBetaSmall
  rcases hBetaSmall with ⟨KβSmall, hKβSmall⟩
  let K : ℕ := max Kδ (max KgradDiff (max Kgrad (max KC (max KBc (max KD (max KL (max KβPos KβSmall)))))))
  refine ⟨K, ?_⟩
  intro t ht α hα
  let x : Point n := method.iterate (κ t)
  let d : Point n := method.searchDirection (κ t)
  let β : ℝ := βTail t
  let xα : Point n := x + (α * β) • d
  let lambdaX : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let deltaLambda : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + β • d) - lambdaX
  let affineBranch : ℝ :=
    -(∑ i : Fin m,
        (deltaLambda i * (problem.constraint i xα - problem.constraint i x) +
          lambdaX i *
            (β *
              (inner ℝ (gradient (problem.constraint i) xα) d -
                inner ℝ (gradient (problem.constraint i) x) d)) +
          α * deltaLambda i * (β * inner ℝ (gradient (problem.constraint i) xα) d)))
  let affine1 : ℝ :=
    ∑ i : Fin m, deltaLambda i * (problem.constraint i xα - problem.constraint i x)
  let affine2 : ℝ :=
    ∑ i : Fin m,
      lambdaX i *
        (β *
          (inner ℝ (gradient (problem.constraint i) xα) d -
            inner ℝ (gradient (problem.constraint i) x) d))
  let affine3 : ℝ :=
    ∑ i : Fin m, α * deltaLambda i * (β * inner ℝ (gradient (problem.constraint i) xα) d)
  let quad1 : ℝ :=
    ∑ i : Fin m,
      (problem.constraint i xα - problem.constraint i x) *
        inner ℝ (gradient (problem.constraint i) xα) d
  let quad2 : ℝ :=
    ∑ i : Fin m,
      problem.constraint i x *
        (inner ℝ (gradient (problem.constraint i) xα) d -
          inner ℝ (gradient (problem.constraint i) x) d)
  let quadraticBranch : ℝ :=
    σbar * β *
      ∑ i : Fin m,
        ((problem.constraint i xα * inner ℝ (gradient (problem.constraint i) xα) d -
          problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d))
  change
    selectedTailPenaltyBranchValue
        problem method pseudoinverseField κ σbar βTail t α ≤
      ε * β
  have hPenaltyBranchEq :
      selectedTailPenaltyBranchValue
          problem method pseudoinverseField κ σbar βTail t α =
        affineBranch + quadraticBranch := by
    -- Expand the frozen tail data once so the branch identity is syntactically identical.
    simpa [selectedTailPenaltyBranchValue, smoothExactPenaltyNonobjectiveBranch,
      x, d, β, xα, lambdaX, deltaLambda, affineBranch, quadraticBranch]
  rw [hPenaltyBranchEq]
  have hKδ' : Kδ ≤ t := le_trans (Nat.le_max_left _ _) ht
  have hKtail1 : max KgradDiff (max Kgrad (max KC (max KBc (max KD (max KL (max KβPos KβSmall))))) ) ≤ t :=
    le_trans (Nat.le_max_right _ _) ht
  have hKgradDiff' : KgradDiff ≤ t := le_trans (Nat.le_max_left _ _) hKtail1
  have hKtail2 : max Kgrad (max KC (max KBc (max KD (max KL (max KβPos KβSmall))))) ≤ t :=
    le_trans (Nat.le_max_right _ _) hKtail1
  have hKgrad' : Kgrad ≤ t := le_trans (Nat.le_max_left _ _) hKtail2
  have hKtail3 : max KC (max KBc (max KD (max KL (max KβPos KβSmall)))) ≤ t :=
    le_trans (Nat.le_max_right _ _) hKtail2
  have hKC' : KC ≤ t := le_trans (Nat.le_max_left _ _) hKtail3
  have hKtail4 : max KBc (max KD (max KL (max KβPos KβSmall))) ≤ t :=
    le_trans (Nat.le_max_right _ _) hKtail3
  have hKBc' : KBc ≤ t := le_trans (Nat.le_max_left _ _) hKtail4
  have hKtail5 : max KD (max KL (max KβPos KβSmall)) ≤ t :=
    le_trans (Nat.le_max_right _ _) hKtail4
  have hKD' : KD ≤ t := le_trans (Nat.le_max_left _ _) hKtail5
  have hKtail6 : max KL (max KβPos KβSmall) ≤ t :=
    le_trans (Nat.le_max_right _ _) hKtail5
  have hKL' : KL ≤ t := le_trans (Nat.le_max_left _ _) hKtail6
  have hKtail7 : max KβPos KβSmall ≤ t := le_trans (Nat.le_max_right _ _) hKtail6
  have hKβPos' : KβPos ≤ t := le_trans (Nat.le_max_left _ _) hKtail7
  have hKβSmall' : KβSmall ≤ t := le_trans (Nat.le_max_right _ _) hKtail7
  have hβ_pos : 0 < β := by
    simpa [β] using hKβPos t hKβPos'
  have hβ_nonneg : 0 ≤ β := hβ_pos.le
  have hβ_small : β < betaRadius := by
    have hBall : β ∈ Metric.ball (0 : ℝ) betaRadius := hKβSmall t hKβSmall'
    simpa [Metric.mem_ball, Real.dist_eq, β, abs_of_pos hβ_pos] using hBall
  have hDirBound : ‖d‖ ≤ D := by
    simpa [d] using hD hKD'
  have hGradAtPoint : ∀ i : Fin m, ‖gradient (problem.constraint i) xα‖ ≤ M := by
    intro i
    simpa [x, d, β, xα] using hGrad hKgrad' α hα i
  have hIncBound :
      ‖problem.constraintVector xα - problem.constraintVector x‖ ≤ C * β := by
    simpa [x, xα, β, abs_of_pos hβ_pos] using hInc hKC' α hα
  have hConstraintBaseBound : ‖problem.constraintVector x‖ ≤ Bc := by
    simpa [x] using hBc hKBc'
  have hLambdaBound : ‖lambdaX‖ ≤ L := by
    simpa [x, d, β, lambdaX] using (hL hKL').1
  have hDeltaBound : ‖deltaLambda‖ ≤ etaδ := by
    simpa [x, d, β, lambdaX, deltaLambda] using hKδ hKδ'
  have hGradDiff := hKgradDiff hKgradDiff' α hα
  have hConstraintGradDiff :
      ∀ i : Fin m, ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ ≤ etaGrad := by
    intro i
    simpa [x, d, β, xα] using (hGradDiff.2 i)
  have hDeltaCoord : ∀ i : Fin m, |deltaLambda i| ≤ etaδ := by
    intro i
    exact le_trans (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le deltaLambda i)) hDeltaBound
  have hSumDelta : ∑ i : Fin m, |deltaLambda i| ≤ (m : ℝ) * etaδ := by
    calc
      ∑ i : Fin m, |deltaLambda i|
          = ∑ i : Fin m, ‖deltaLambda i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, ‖deltaLambda‖ := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            exact PiLp.norm_apply_le deltaLambda i
      _ = (m : ℝ) * ‖deltaLambda‖ := by simp [nsmul_eq_mul]
      _ ≤ (m : ℝ) * etaδ := by gcongr
  have hSumLambda : ∑ i : Fin m, |lambdaX i| ≤ (m : ℝ) * L := by
    calc
      ∑ i : Fin m, |lambdaX i|
          = ∑ i : Fin m, ‖lambdaX i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, ‖lambdaX‖ := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            exact PiLp.norm_apply_le lambdaX i
      _ = (m : ℝ) * ‖lambdaX‖ := by simp [nsmul_eq_mul]
      _ ≤ (m : ℝ) * L := by gcongr
  have hSumConstraintBase : ∑ i : Fin m, |problem.constraint i x| ≤ (m : ℝ) * Bc := by
    calc
      ∑ i : Fin m, |problem.constraint i x|
          = ∑ i : Fin m, ‖(problem.constraintVector x) i‖ := by
              simp [EqualityConstrainedProblem.constraintVector, x, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, ‖problem.constraintVector x‖ := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            exact PiLp.norm_apply_le (problem.constraintVector x) i
      _ = (m : ℝ) * ‖problem.constraintVector x‖ := by simp [nsmul_eq_mul]
      _ ≤ (m : ℝ) * Bc := by gcongr
  have hSumInc : ∑ i : Fin m, |problem.constraint i xα - problem.constraint i x| ≤ (m : ℝ) * C * β := by
    calc
      ∑ i : Fin m, |problem.constraint i xα - problem.constraint i x|
          = ∑ i : Fin m, ‖(problem.constraintVector xα - problem.constraintVector x) i‖ := by
              simp [EqualityConstrainedProblem.constraintVector, x, xα, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, ‖problem.constraintVector xα - problem.constraintVector x‖ := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            exact PiLp.norm_apply_le (problem.constraintVector xα - problem.constraintVector x) i
      _ = (m : ℝ) * ‖problem.constraintVector xα - problem.constraintVector x‖ := by
            simp [nsmul_eq_mul]
      _ ≤ (m : ℝ) * (C * β) := by gcongr
      _ = (m : ℝ) * C * β := by ring
  have hInnerDiffBound :
      ∀ i : Fin m,
        |inner ℝ (gradient (problem.constraint i) xα) d -
            inner ℝ (gradient (problem.constraint i) x) d| ≤
          etaGrad * D := by
    intro i
    calc
      |inner ℝ (gradient (problem.constraint i) xα) d -
          inner ℝ (gradient (problem.constraint i) x) d|
          = |inner ℝ (gradient (problem.constraint i) xα - gradient (problem.constraint i) x) d| := by
              simp [sub_eq_add_neg, inner_add_left, inner_neg_left]
      _ ≤ ‖gradient (problem.constraint i) xα - gradient (problem.constraint i) x‖ * ‖d‖ := by
            simpa [real_inner_comm] using
              abs_real_inner_le_norm
                (gradient (problem.constraint i) xα - gradient (problem.constraint i) x)
                d
      _ ≤ etaGrad * D := by
            gcongr
            exact hConstraintGradDiff i
  have hInnerBound :
      ∀ i : Fin m, |inner ℝ (gradient (problem.constraint i) xα) d| ≤ M * D := by
    intro i
    calc
      |inner ℝ (gradient (problem.constraint i) xα) d| ≤
          ‖gradient (problem.constraint i) xα‖ * ‖d‖ := by
            simpa [real_inner_comm] using abs_real_inner_le_norm (gradient (problem.constraint i) xα) d
      _ ≤ M * D := by
            gcongr
            exact hGradAtPoint i
  have hAlphaAbs : |α| ≤ 1 := by
    rw [abs_of_nonneg hα.1]
    exact hα.2
  have hAffineEq : affineBranch = -(affine1 + affine2 + affine3) := by
    dsimp [affineBranch, affine1, affine2, affine3]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hQuadraticEq : quadraticBranch = σbar * β * (quad1 + quad2) := by
    dsimp [quadraticBranch, quad1, quad2]
    congr 2
    calc
      ∑ i : Fin m,
          ((problem.constraint i xα * inner ℝ (gradient (problem.constraint i) xα) d -
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d))
          =
            ∑ i : Fin m,
              ((problem.constraint i xα - problem.constraint i x) *
                  inner ℝ (gradient (problem.constraint i) xα) d +
                problem.constraint i x *
                  (inner ℝ (gradient (problem.constraint i) xα) d -
                    inner ℝ (gradient (problem.constraint i) x) d)) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              ring
      _ = quad1 + quad2 := by
            dsimp [quad1, quad2]
            rw [Finset.sum_add_distrib]
  have hAffine1Bound : |affine1| ≤ etaδ * ((m : ℝ) * C * β) := by
    calc
      |affine1|
          = |∑ i : Fin m, deltaLambda i * (problem.constraint i xα - problem.constraint i x)| := by
              rfl
      _ ≤ ∑ i : Fin m, |deltaLambda i * (problem.constraint i xα - problem.constraint i x)| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |deltaLambda i| * |problem.constraint i xα - problem.constraint i x| := by
            simp [abs_mul]
      _ ≤ ∑ i : Fin m, etaδ * |problem.constraint i xα - problem.constraint i x| := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            gcongr
            exact hDeltaCoord i
      _ = etaδ * ∑ i : Fin m, |problem.constraint i xα - problem.constraint i x| := by
            rw [Finset.mul_sum]
      _ ≤ etaδ * ((m : ℝ) * C * β) := by
            gcongr
  have hAffine2Bound : |affine2| ≤ β * ((m : ℝ) * L * etaGrad * D) := by
    calc
      |affine2|
          = |∑ i : Fin m,
              lambdaX i *
                (β *
                  (inner ℝ (gradient (problem.constraint i) xα) d -
                    inner ℝ (gradient (problem.constraint i) x) d))| := by
              rfl
      _ ≤ ∑ i : Fin m,
            |lambdaX i *
              (β *
                (inner ℝ (gradient (problem.constraint i) xα) d -
                  inner ℝ (gradient (problem.constraint i) x) d))| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |lambdaX i| *
            (β *
              |inner ℝ (gradient (problem.constraint i) xα) d -
                inner ℝ (gradient (problem.constraint i) x) d|) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
      _ ≤ ∑ i : Fin m, |lambdaX i| * (β * (etaGrad * D)) := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            gcongr
            exact hInnerDiffBound i
      _ = (∑ i : Fin m, |lambdaX i|) * (β * (etaGrad * D)) := by
            rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * L) * (β * (etaGrad * D)) := by
            gcongr
      _ = β * ((m : ℝ) * L * etaGrad * D) := by
            ring
  have hAffine3Bound : |affine3| ≤ β * ((m : ℝ) * etaδ * M * D) := by
    calc
      |affine3|
          = |∑ i : Fin m, α * deltaLambda i * (β * inner ℝ (gradient (problem.constraint i) xα) d)| := by
              rfl
      _ ≤ ∑ i : Fin m, |α * deltaLambda i * (β * inner ℝ (gradient (problem.constraint i) xα) d)| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |α| * |deltaLambda i| *
            (β * |inner ℝ (gradient (problem.constraint i) xα) d|) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ_pos]
      _ ≤ ∑ i : Fin m, |deltaLambda i| * (β * (M * D)) := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            have hInner := hInnerBound i
            have hAlphaScale :
                |α| * |deltaLambda i| ≤ |deltaLambda i| := by
              nlinarith [hAlphaAbs, abs_nonneg (deltaLambda i)]
            calc
              |α| * |deltaLambda i| * (β * |inner ℝ (gradient (problem.constraint i) xα) d|)
                  ≤ |deltaLambda i| * (β * |inner ℝ (gradient (problem.constraint i) xα) d|) := by
                    exact mul_le_mul_of_nonneg_right hAlphaScale (by positivity)
              _ ≤ |deltaLambda i| * (β * (M * D)) := by
                    apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    apply mul_le_mul_of_nonneg_left hInner hβ_nonneg
      _ = (∑ i : Fin m, |deltaLambda i|) * (β * (M * D)) := by
            rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * etaδ) * (β * (M * D)) := by
            gcongr
      _ = β * ((m : ℝ) * etaδ * M * D) := by
            ring
  have hQuad1Base : |quad1| ≤ ((m : ℝ) * C * β) * (M * D) := by
    calc
      |quad1|
          = |∑ i : Fin m,
              (problem.constraint i xα - problem.constraint i x) *
                inner ℝ (gradient (problem.constraint i) xα) d| := by
              rfl
      _ ≤ ∑ i : Fin m,
            |(problem.constraint i xα - problem.constraint i x) *
              inner ℝ (gradient (problem.constraint i) xα) d| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |problem.constraint i xα - problem.constraint i x| *
            |inner ℝ (gradient (problem.constraint i) xα) d| := by
            simp [abs_mul]
      _ ≤ ∑ i : Fin m, |problem.constraint i xα - problem.constraint i x| * (M * D) := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            gcongr
            exact hInnerBound i
      _ = (∑ i : Fin m, |problem.constraint i xα - problem.constraint i x|) * (M * D) := by
            rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * C * β) * (M * D) := by
            exact mul_le_mul_of_nonneg_right hSumInc (by positivity)
  have hQuad2Base : |quad2| ≤ ((m : ℝ) * Bc) * (etaGrad * D) := by
    calc
      |quad2|
          = |∑ i : Fin m,
              problem.constraint i x *
                (inner ℝ (gradient (problem.constraint i) xα) d -
                  inner ℝ (gradient (problem.constraint i) x) d)| := by
              rfl
      _ ≤ ∑ i : Fin m,
            |problem.constraint i x *
              (inner ℝ (gradient (problem.constraint i) xα) d -
                inner ℝ (gradient (problem.constraint i) x) d)| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |problem.constraint i x| *
            |inner ℝ (gradient (problem.constraint i) xα) d -
              inner ℝ (gradient (problem.constraint i) x) d| := by
            simp [abs_mul]
      _ ≤ ∑ i : Fin m, |problem.constraint i x| * (etaGrad * D) := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            exact mul_le_mul_of_nonneg_left (hInnerDiffBound i) (abs_nonneg _)
      _ = (∑ i : Fin m, |problem.constraint i x|) * (etaGrad * D) := by
            rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * Bc) * (etaGrad * D) := by
            gcongr
  have hQuad1Scaled : |σbar * β * quad1| ≤ |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ) := by
    calc
      |σbar * β * quad1| = |σbar| * β * |quad1| := by
            rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
      _ ≤ |σbar| * β * (((m : ℝ) * C * β) * (M * D)) := by
            gcongr
      _ = |σbar| * ((m : ℝ) * C * M * D) * β ^ (2 : ℕ) := by
            ring
  have hQuad2Scaled : |σbar * β * quad2| ≤ β * (|σbar| * (m : ℝ) * Bc * etaGrad * D) := by
    calc
      |σbar * β * quad2| = |σbar| * β * |quad2| := by
            rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
      _ ≤ |σbar| * β * (((m : ℝ) * Bc) * (etaGrad * D)) := by
            gcongr
      _ = β * (|σbar| * (m : ℝ) * Bc * etaGrad * D) := by
            ring
  have hAffineAbs : |affineBranch| ≤ |affine1| + |affine2| + |affine3| := by
    rw [hAffineEq, abs_neg]
    calc
      |affine1 + affine2 + affine3| ≤ |affine1 + affine2| + |affine3| := abs_add_le _ _
      _ ≤ (|affine1| + |affine2|) + |affine3| := by
            exact add_le_add (abs_add_le _ _) le_rfl
      _ = |affine1| + |affine2| + |affine3| := by ring
  have hQuadraticAbs : |quadraticBranch| ≤ |σbar * β * quad1| + |σbar * β * quad2| := by
    rw [hQuadraticEq]
    calc
      |σbar * β * (quad1 + quad2)| = |σbar * β * quad1 + σbar * β * quad2| := by ring_nf
      _ ≤ |σbar * β * quad1| + |σbar * β * quad2| := abs_add_le _ _
  have hDeltaBudget :
      etaδ * ((m : ℝ) * C + (m : ℝ) * M * D) ≤ ε / 3 := by
    have hCoeffLe : (m : ℝ) * C + (m : ℝ) * M * D ≤ Aδ := by
      dsimp [Aδ]
      linarith
    have hEq : etaδ * Aδ = ε / 3 := by
      dsimp [etaδ]
      field_simp [hAδ_pos.ne']
    calc
      etaδ * ((m : ℝ) * C + (m : ℝ) * M * D) ≤ etaδ * Aδ := by
        exact mul_le_mul_of_nonneg_left hCoeffLe hEtaδ_pos.le
      _ = ε / 3 := hEq
  have hGradBudget :
      etaGrad * ((m : ℝ) * L * D + |σbar| * (m : ℝ) * Bc * D) ≤ ε / 3 := by
    have hCoeffLe : (m : ℝ) * L * D + |σbar| * (m : ℝ) * Bc * D ≤ Agrad := by
      dsimp [Agrad]
      have hAbs : 0 ≤ |σbar| := abs_nonneg σbar
      linarith
    have hEq : etaGrad * Agrad = ε / 3 := by
      dsimp [etaGrad]
      field_simp [hAgrad_pos.ne']
    calc
      etaGrad * ((m : ℝ) * L * D + |σbar| * (m : ℝ) * Bc * D) ≤ etaGrad * Agrad := by
        exact mul_le_mul_of_nonneg_left hCoeffLe hEtaGrad_pos.le
      _ = ε / 3 := hEq
  have hDeltaGroup : |affine1| + |affine3| ≤ (ε / 3) * β := by
    -- Route correction: move the first one-third scalar budget into a support lemma so this
    -- eventual proof only assembles already-normalized component estimates.
    exact deltaGroupBudgetBound hβ_nonneg hDeltaBudget hAffine1Bound hAffine3Bound
  have hGradGroup : |affine2| + |σbar * β * quad2| ≤ (ε / 3) * β := by
    -- Route correction: the second one-third scalar budget is also discharged in its own
    -- declaration to reset elaboration budget before the final penalty-branch assembly.
    exact gradGroupBudgetBound hβ_nonneg hGradBudget hAffine2Bound hQuad2Scaled
  have hBetaGroup : |σbar * β * quad1| ≤ (ε / 3) * β := by
    simpa [Aβ, betaRadius] using
      quad1ScaledBudgetBound
        m
        (Aβ := Aβ)
        (betaRadius := betaRadius)
        (hAβ := by
          dsimp [Aβ]
          ring)
        (hBetaRadius := by
          dsimp [betaRadius])
        hAβ_pos
        hβ_nonneg
        hβ_small
        hQuad1Scaled
  have hAbs :
      |affineBranch + quadraticBranch| ≤ ε * β := by
    have hBudget :
        |affineBranch + quadraticBranch| ≤
          (|affine1| + |affine2| + |affine3|) +
            (|σbar * β * quad1| + |σbar * β * quad2|) := by
      exact le_trans (abs_add_le _ _) (add_le_add hAffineAbs hQuadraticAbs)
    exact combinePenaltyBranchBudgets hBudget hDeltaGroup hGradGroup hBetaGroup
  exact le_trans (le_abs_self _) hAbs

/-- Helper for Chapter12 Lemma 12.7.2: after freezing one common endpoint-multiplier bound and
one common neighborhood for the normalized trial segments, the remaining analytic frontier is a
tail-uniform estimate of the explicit predecessor-profile derivative deviation
`deriv g α - deriv g 0`. -/
private lemma selectedTailPredecessorDerivativeDeviationBudget
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {σbar ν : ℝ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    (hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          let xTrial := method.iterate (κ t) + βTail t • method.searchDirection (κ t)
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤ L ∧
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                xTrial‖ ≤ L)
    (hSegmentNear :
      ∀ {ε : ℝ}, 0 < ε →
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ‖method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) - xBar‖ < ε)
    (hβPos : ∀ᶠ t : ℕ in atTop, 0 < βTail t)
    (hν : 0 < ν) :
    ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
      let k := κ t
      let β := βTail t
      let g : ℝ → ℝ := fun α : ℝ ↦
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          β
          σbar
          α
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        deriv g α - deriv g 0 ≤ (1 - method.μ) * ν * β := by
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κ t))
        hdTail with
    ⟨D, hD_pos, KD, hD⟩
  have hμ_lt_one : method.μ < 1 := by
    exact lt_trans method.toPowellYuanMethod.mu_mem.2 (by norm_num)
  have hBudget_pos : 0 < ((1 - method.μ) * ν) / 2 := by
    have hCoeffPos : 0 < (1 - method.μ) * ν := by
      nlinarith [hν, hμ_lt_one]
    linarith
  let εObj : ℝ := (((1 - method.μ) * ν) / 2) / D
  have hεObj_pos : 0 < εObj := by
    dsimp [εObj]
    positivity
  rcases
      selectedTailSegmentGradientDifference_small_eventually
        problem
        method
        hObjectiveC1
        hConstraintC1
        hxTail
        hdTail
        hβTail
        hεObj_pos with
    ⟨KgradDiff, hKgradDiff⟩
  rcases
      selectedTailPenaltyBranchBudget_eventually
        problem
        method
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        hxTail
        hdTail
        hβTail
        hEndpointBound
        hβPos
        (((1 - method.μ) * ν) / 2)
        hBudget_pos with
    ⟨Kpen, hKpen⟩
  rw [Filter.eventually_atTop] at hβPos
  rcases hβPos with ⟨KβPos, hKβPos⟩
  let K : ℕ := max KD (max KgradDiff (max Kpen KβPos))
  refine ⟨K, ?_⟩
  intro t ht
  dsimp
  let k := κ t
  let β := βTail t
  let g : ℝ → ℝ := fun α : ℝ ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      (method.iterate k)
      (method.searchDirection k)
      β
      σbar
      α
  intro α hα
  let x : Point n := method.iterate k
  let d : Point n := method.searchDirection k
  let xα : Point n := x + (α * β) • d
  let lambdaX : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let deltaLambda : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + β • d) - lambdaX
  let penaltyBranch : ℝ :=
    smoothExactPenaltyNonobjectiveBranch problem x d β σbar α lambdaX deltaLambda
  have hKD' : KD ≤ t := le_trans (Nat.le_max_left _ _) ht
  have hKtail : max KgradDiff (max Kpen KβPos) ≤ t := le_trans (Nat.le_max_right _ _) ht
  have hKgradDiff' : KgradDiff ≤ t := le_trans (Nat.le_max_left _ _) hKtail
  have hKtail' : max Kpen KβPos ≤ t := le_trans (Nat.le_max_right _ _) hKtail
  have hKpen' : Kpen ≤ t := le_trans (Nat.le_max_left _ _) hKtail'
  have hKβPos' : KβPos ≤ t := le_trans (Nat.le_max_right _ _) hKtail'
  have hβ_pos : 0 < β := by
    simpa [β] using hKβPos t hKβPos'
  have hDirBound : ‖d‖ ≤ D := by
    simpa [d] using hD hKD'
  have hGradDiff := hKgradDiff hKgradDiff' α (Set.mem_Icc_of_Ioo hα)
  have hObjectiveGradDiff :
      ‖gradient problem.objective xα - gradient problem.objective x‖ ≤ εObj := hGradDiff.1
  have hPenalty : penaltyBranch ≤
        (((1 - method.μ) * ν) / 2) * β := by
    simpa [selectedTailPenaltyBranchValue, x, d, β, xα, lambdaX, deltaLambda, penaltyBranch] using
      hKpen hKpen' α (Set.mem_Icc_of_Ioo hα)
  have hObjectiveBranch :
      β *
          (inner ℝ (gradient problem.objective xα) d -
            inner ℝ (gradient problem.objective x) d) ≤
        (((1 - method.μ) * ν) / 2) * β := by
    have hInnerLe :
        inner ℝ (gradient problem.objective xα) d -
            inner ℝ (gradient problem.objective x) d ≤
          ‖gradient problem.objective xα - gradient problem.objective x‖ * ‖d‖ := by
      calc
        inner ℝ (gradient problem.objective xα) d -
            inner ℝ (gradient problem.objective x) d
            = inner ℝ (gradient problem.objective xα - gradient problem.objective x) d := by
                simp [sub_eq_add_neg, inner_add_left, inner_neg_left]
        _ ≤ ‖gradient problem.objective xα - gradient problem.objective x‖ * ‖d‖ := by
              simpa [real_inner_comm] using
                real_inner_le_norm
                  (gradient problem.objective xα - gradient problem.objective x)
                  d
    have hObjBound :
        ‖gradient problem.objective xα - gradient problem.objective x‖ * ‖d‖ ≤
          εObj * D := by
      exact
        mul_le_mul hObjectiveGradDiff hDirBound
          (norm_nonneg _) hεObj_pos.le
    have hObjEq : εObj * D = ((1 - method.μ) * ν) / 2 := by
      dsimp [εObj]
      field_simp [hD_pos.ne']
    calc
      β *
          (inner ℝ (gradient problem.objective xα) d -
            inner ℝ (gradient problem.objective x) d)
          ≤ β * (‖gradient problem.objective xα - gradient problem.objective x‖ * ‖d‖) := by
              exact mul_le_mul_of_nonneg_left hInnerLe hβ_pos.le
      _ ≤ β * (εObj * D) := by
            exact mul_le_mul_of_nonneg_left hObjBound hβ_pos.le
      _ = (((1 - method.μ) * ν) / 2) * β := by
            rw [hObjEq]
            ring
  -- Route correction: the derivative is normalized once, then the objective branch and the
  -- combined penalty branch are each given half of the final budget.
  calc
    deriv g α - deriv g 0
        =
          β *
              (inner ℝ (gradient problem.objective xα) d -
                inner ℝ (gradient problem.objective x) d) +
            penaltyBranch := by
            simpa [g, x, d, β, xα, lambdaX, deltaLambda, penaltyBranch,
              smoothExactPenaltyTrialPathDerivativeDeviation] using
              (smoothExactPenaltyTrialPath_deriv_sub_zero_eq
                problem
                hObjectiveC1
                hConstraintC1
                pseudoinverseField
                x
                d
                β
                σbar
                α)
    _ ≤ (((1 - method.μ) * ν) / 2) * β + (((1 - method.μ) * ν) / 2) * β := by
          linarith [hObjectiveBranch, hPenalty]
    _ = (1 - method.μ) * ν * β := by ring

/-- Helper for Chapter12 Lemma 12.7.2: after transporting the predecessor trial to the
explicit normalized profile, the remaining analytic work is exactly one tail-uniform bridge that
packages both mean-value regularity on `[0, 1]` and the derivative comparison back to the
origin. -/
private lemma selectedTailPredecessorProfileBridge
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {σbar ν : ℝ} {xBar dBar : Point n} {βTail : ℕ → ℝ}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hβTail : Tendsto βTail atTop (nhds (0 : ℝ)))
    (hβPos : ∀ᶠ t : ℕ in atTop, 0 < βTail t)
    (hν : 0 < ν)
    (hLiveSigma :
      ∀ ⦃t i : ℕ⦄,
        i ≤ method.acceptedInnerIndex (κ t) →
          method.sigma (κ t) i = σbar) :
    ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
      let k := κ t
      let j := method.acceptedInnerIndex k - 1
      let β := βTail t
      let g : ℝ → ℝ := fun α : ℝ ↦
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          β
          σbar
          α
      ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
        DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          deriv g α - deriv g 0 ≤ (1 - method.μ) * ν * β) := by
  have hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          let xTrial := method.iterate (κ t) + βTail t • method.searchDirection (κ t)
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤ L ∧
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                xTrial‖ ≤ L :=
    selectedTailPredecessorEndpointMultiplierBound
      problem
      method
      hObjectiveC1
      hConstraintC1
      pseudoinverseField
      hPseudoInv
      hA_fullColumnRank
      hxTail
      hdTail
      hβTail
  have hSegmentNear :
      ∀ {ε : ℝ}, 0 < ε →
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ‖method.iterate (κ t) + (α * βTail t) • method.searchDirection (κ t) - xBar‖ < ε := by
    intro ε hε
    -- Isolate the uniform segment-control step once; the remaining unsolved part is the
    -- derivative budget on that controlled segment.
    exact
      selectedTailTrialSegment_eventuallyNear
        method
        hxTail
        hdTail
        hβTail
        hε
  rcases
      selectedTailPredecessorDerivativeDeviationBudget
        problem
        method
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        (κ := κ)
        (σbar := σbar)
        (ν := ν)
        (xBar := xBar)
        (dBar := dBar)
        (βTail := βTail)
        hxTail
        hdTail
        hβTail
        hEndpointBound
        hSegmentNear
        hβPos
        hν with
    ⟨Kdev, hKdev⟩
  refine ⟨Kdev, ?_⟩
  intro t _ht
  let k := κ t
  let j := method.acceptedInnerIndex k - 1
  let β := βTail t
  let g : ℝ → ℝ := fun α : ℝ ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      (method.iterate k)
      (method.searchDirection k)
      β
      σbar
      α
  have hRegularity :
      ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
        DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := by
    -- The fixed predecessor profile has the regularity required by the mean-value theorem.
    simpa [k, j, β, g] using
      smoothExactPenaltyTrialPath_regularOnUnitInterval
        problem
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        (method.iterate k)
        (method.searchDirection k)
        β
        σbar
  refine ⟨hRegularity.1, hRegularity.2, ?_⟩
  intro α hα
  -- The analytic budget is already phrased relative to `deriv g 0`; the final transport back
  -- to `β * Φ'(0)` is performed downstream, where the normalized-profile derivative owner is
  -- available.
  exact hKdev _ht α hα

/-- Helper for Chapter12 Lemma 12.7.2: once the accepted selected-tail steplengths tend to `0`,
one can refine to a subsequence on which every accepted inner-loop index is positive. -/
private lemma selectedTailPositiveAcceptedRefinement
    (method : SmoothExactPenaltyMethod n m)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {κ : ℕ → ℕ}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hStepTail :
      Tendsto (fun t : ℕ ↦ method.stepSizeAt (κ t)) atTop (nhds (0 : ℝ))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ t : ℕ, 0 < method.acceptedInnerIndex (κ (τ t)) := by
  rcases selectedTailAcceptedIndexZeroOrPositiveSubsequence method (κ := κ) with
    hEventuallyZero | hPositive
  · have hEventuallySmall :
        ∀ᶠ t : ℕ in atTop, method.stepSizeAt (κ t) < 1 / 2 := by
      exact (tendsto_order.1 hStepTail).2 (1 / 2) (by norm_num)
    have hEventuallyOne :
        ∀ᶠ t : ℕ in atTop, method.stepSizeAt (κ t) = 1 := by
      filter_upwards [hEventuallyZero] with t ht
      -- Along the zero-index branch, the accepted steplength is always the initial trial `1`.
      exact
        stepSizeAt_eq_one_of_acceptedInnerIndex_eq_zero
          method
          (hκPos t)
          (hNoTermination (κ t) (hκPos t))
          ht
    have hEventuallyFalse : ∀ᶠ t : ℕ in atTop, False := by
      filter_upwards [hEventuallySmall, hEventuallyOne] with t htSmall htOne
      linarith [htSmall, htOne]
    have : False := by
      rw [Filter.eventually_atTop] at hEventuallyFalse
      rcases hEventuallyFalse with ⟨K, hK⟩
      exact hK K le_rfl
    exact False.elim this
  · exact hPositive

/-- Helper for Chapter12 Lemma 12.7.2: any selected tail of positive nonterminated stages has
bounded accepted steplengths, so the scalar line-search data admit subsequential compactness. -/
private lemma stepSizeAlong_bounded_of_positive
    (method : SmoothExactPenaltyMethod n m)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {κ : ℕ → ℕ}
    (hκpos : ∀ t : ℕ, 1 ≤ κ t) :
    Bornology.IsBounded (Set.range fun t : ℕ ↦ method.stepSizeAt (κ t)) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ?_
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, Real.norm_eq_abs]
  have hBounds :=
    stepSizeAt_nonneg_le_one_of_not_terminated
      method
      (hκpos t)
      (hNoTermination (κ t) (hκpos t))
  simpa [abs_of_nonneg hBounds.1] using hBounds.2

/-- Helper for Chapter12 Lemma 12.7.2: if the actual search-direction norms do not converge to
`0` on the active no-termination branch, then one can pass to a strictly monotone selected tail
on which the iterates, search directions, Hessian operators, and accepted steplengths all have
cluster-point convergence, while the search-direction norms stay uniformly bounded below and the
accepted penalty parameter stays equal to one fixed positive value `σ̄`. -/
private lemma badSubsequenceWithConvergentStageData
    (method : SmoothExactPenaltyMethod n m)
    (hPenaltyStabilizes : ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt method k')
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ ‖method.searchDirection k‖) atTop (nhds (0 : ℝ)))
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∃ η > 0, ∃ σbar > 0, ∃ κ : ℕ → ℕ,
      ∃ xBar : Point n, ∃ dBar : Point n, ∃ BBar : Point n →L[ℝ] Point n, ∃ βBar : ℝ,
        StrictMono κ ∧
          (∀ t : ℕ, 1 ≤ κ t) ∧
          Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar) ∧
          Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar) ∧
          Tendsto (fun t : ℕ ↦ method.hessianOperator (κ t)) atTop (nhds BBar) ∧
          Tendsto (fun t : ℕ ↦ method.stepSizeAt (κ t)) atTop (nhds βBar) ∧
          (∀ t : ℕ, η ≤ ‖method.searchDirection (κ t)‖) ∧
          (∀ t : ℕ, method.acceptedPenaltyParameter (κ t) = σbar) := by
  have hActualIterates :=
    actualIterates_bounded_of_noTermination method hx_bounded hNoTermination
  have hActualDirections :=
    actualSearchDirections_bounded_of_noTermination method hd_bounded hNoTermination
  have hActualHessians :=
    actualHessianOperators_bounded_of_noTermination method hB_bounded hNoTermination
  rcases
      refineSubsequenceWithPositiveSearchDirectionNorm
        method
        hNot with
    ⟨η, hη, κBad, hκBad, hκBadNorm⟩
  rcases
      acceptedSigma_eq_sourcePenalty_on_noTermination_tail
        method
        hPenaltyStabilizes
        hNoTermination with
    ⟨k0, hk0, hσbar, hSigmaTail⟩
  let κ0 : ℕ → ℕ := fun t : ℕ ↦ κBad (t + k0)
  have hκ0 : StrictMono κ0 := by
    intro a b hab
    exact hκBad (Nat.add_lt_add_right hab k0)
  have hκ0_ge : ∀ t : ℕ, k0 ≤ κ0 t := by
    intro t
    have hDiag : t + k0 ≤ κBad (t + k0) := self_le_of_strictMono_nat hκBad (t + k0)
    exact le_trans (Nat.le_add_left k0 t) hDiag
  have hκ0_pos : ∀ t : ℕ, 1 ≤ κ0 t := by
    intro t
    exact le_trans hk0 (hκ0_ge t)
  have hκ0Norm : ∀ t : ℕ, η ≤ ‖method.searchDirection (κ0 t)‖ := by
    intro t
    exact hκBadNorm (t + k0)
  have hκ0Sigma : ∀ t : ℕ, method.acceptedPenaltyParameter (κ0 t) = sourcePenaltyParameter method k0 0 := by
    intro t
    rw [PowellYuanMethod.acceptedPenaltyParameter_eq]
    exact hSigmaTail (κ0 t) (hκ0_ge t)
  have hIterateBoundedAlong :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ method.iterate (κ0 t)) :=
    hActualIterates.subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨κ0 t, rfl⟩
  -- First refine the bad tail so the primal iterates converge.
  obtain ⟨xBar, _hxClosure, χx, hχx, hχxTendsto⟩ :=
    tendsto_subseq_of_bounded hIterateBoundedAlong
      (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let κ1 : ℕ → ℕ := fun t : ℕ ↦ κ0 (χx t)
  have hκ1 : StrictMono κ1 := hκ0.comp hχx
  have hκ1_pos : ∀ t : ℕ, 1 ≤ κ1 t := by
    intro t
    exact hκ0_pos (χx t)
  have hκ1Norm : ∀ t : ℕ, η ≤ ‖method.searchDirection (κ1 t)‖ := by
    intro t
    exact hκ0Norm (χx t)
  have hκ1Sigma : ∀ t : ℕ, method.acceptedPenaltyParameter (κ1 t) = sourcePenaltyParameter method k0 0 := by
    intro t
    exact hκ0Sigma (χx t)
  have hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ1 t)) atTop (nhds xBar) := by
    convert hχxTendsto using 1
    funext t
    rfl
  have hDirectionBoundedAlong :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ method.searchDirection (κ1 t)) :=
    hActualDirections.subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨κ1 t, rfl⟩
  -- Next refine along the same tail so the search directions converge.
  obtain ⟨dBar, _hdClosure, χd, hχd, hχdTendsto⟩ :=
    tendsto_subseq_of_bounded hDirectionBoundedAlong
      (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let κ2 : ℕ → ℕ := fun t : ℕ ↦ κ1 (χd t)
  have hκ2 : StrictMono κ2 := hκ1.comp hχd
  have hκ2_pos : ∀ t : ℕ, 1 ≤ κ2 t := by
    intro t
    exact hκ1_pos (χd t)
  have hκ2Norm : ∀ t : ℕ, η ≤ ‖method.searchDirection (κ2 t)‖ := by
    intro t
    exact hκ1Norm (χd t)
  have hκ2Sigma : ∀ t : ℕ, method.acceptedPenaltyParameter (κ2 t) = sourcePenaltyParameter method k0 0 := by
    intro t
    exact hκ1Sigma (χd t)
  have hIterateTendsto₂ :
      Tendsto (fun t : ℕ ↦ method.iterate (κ2 t)) atTop (nhds xBar) := by
    convert hIterateTendsto.comp hχd.tendsto_atTop using 1
    funext t
    rfl
  have hDirectionTendsto :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ2 t)) atTop (nhds dBar) := by
    convert hχdTendsto using 1
    funext t
    rfl
  have hHessianBoundedAlong :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ method.hessianOperator (κ2 t)) :=
    hActualHessians.subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨κ2 t, rfl⟩
  -- A third refinement makes the Hessian-model sequence converge as well.
  obtain ⟨BBar, _hBClosure, χB, hχB, hχBTendsto⟩ :=
    tendsto_subseq_of_bounded hHessianBoundedAlong
      (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let κ3 : ℕ → ℕ := fun t : ℕ ↦ κ2 (χB t)
  have hκ3 : StrictMono κ3 := hκ2.comp hχB
  have hκ3_pos : ∀ t : ℕ, 1 ≤ κ3 t := by
    intro t
    exact hκ2_pos (χB t)
  have hκ3Norm : ∀ t : ℕ, η ≤ ‖method.searchDirection (κ3 t)‖ := by
    intro t
    exact hκ2Norm (χB t)
  have hκ3Sigma : ∀ t : ℕ, method.acceptedPenaltyParameter (κ3 t) = sourcePenaltyParameter method k0 0 := by
    intro t
    exact hκ2Sigma (χB t)
  have hIterateTendsto₃ :
      Tendsto (fun t : ℕ ↦ method.iterate (κ3 t)) atTop (nhds xBar) := by
    convert hIterateTendsto₂.comp hχB.tendsto_atTop using 1
    funext t
    rfl
  have hDirectionTendsto₃ :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ3 t)) atTop (nhds dBar) := by
    convert hDirectionTendsto.comp hχB.tendsto_atTop using 1
    funext t
    rfl
  have hHessianTendsto :
      Tendsto (fun t : ℕ ↦ method.hessianOperator (κ3 t)) atTop (nhds BBar) := by
    convert hχBTendsto using 1
    funext t
    rfl
  have hStepBoundedAlong :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ method.stepSizeAt (κ3 t)) :=
    stepSizeAlong_bounded_of_positive method hNoTermination hκ3_pos
  -- Finally refine once more to capture a convergent scalar accepted-step tail.
  obtain ⟨βBar, _hβClosure, χβ, hχβ, hχβTendsto⟩ :=
    tendsto_subseq_of_bounded hStepBoundedAlong
      (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let κFinal : ℕ → ℕ := fun t : ℕ ↦ κ3 (χβ t)
  have hκFinal : StrictMono κFinal := hκ3.comp hχβ
  have hκFinal_pos : ∀ t : ℕ, 1 ≤ κFinal t := by
    intro t
    exact hκ3_pos (χβ t)
  have hκFinalNorm : ∀ t : ℕ, η ≤ ‖method.searchDirection (κFinal t)‖ := by
    intro t
    exact hκ3Norm (χβ t)
  have hκFinalSigma :
      ∀ t : ℕ, method.acceptedPenaltyParameter (κFinal t) = sourcePenaltyParameter method k0 0 := by
    intro t
    exact hκ3Sigma (χβ t)
  have hIterateTendstoFinal :
      Tendsto (fun t : ℕ ↦ method.iterate (κFinal t)) atTop (nhds xBar) := by
    convert hIterateTendsto₃.comp hχβ.tendsto_atTop using 1
    funext t
    rfl
  have hDirectionTendstoFinal :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κFinal t)) atTop (nhds dBar) := by
    convert hDirectionTendsto₃.comp hχβ.tendsto_atTop using 1
    funext t
    rfl
  have hHessianTendstoFinal :
      Tendsto (fun t : ℕ ↦ method.hessianOperator (κFinal t)) atTop (nhds BBar) := by
    convert hHessianTendsto.comp hχβ.tendsto_atTop using 1
    funext t
    rfl
  have hStepTendstoFinal :
      Tendsto (fun t : ℕ ↦ method.stepSizeAt (κFinal t)) atTop (nhds βBar) := by
    convert hχβTendsto using 1
    funext t
    rfl
  refine ⟨η, hη, sourcePenaltyParameter method k0 0, hσbar, κFinal,
    xBar, dBar, BBar, βBar, hκFinal, hκFinal_pos,
    hIterateTendstoFinal, hDirectionTendstoFinal, hHessianTendstoFinal,
    hStepTendstoFinal, hκFinalNorm, hκFinalSigma⟩

/-- Helper for Chapter12 Lemma 12.7.2: a Pythagorean norm split forces the feasible-gap
component to stay no larger than the original direction. -/
private lemma pythagoreanGapNorm_le
    {d y : Point n}
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    ‖d - y‖ ≤ ‖d‖ := by
  -- The Pythagorean identity makes the gap norm one summand of the total squared norm.
  nlinarith [sq_nonneg ‖y‖, norm_nonneg (d - y), norm_nonneg d, hPythag]

/-- Helper for Chapter12 Lemma 12.7.2: a Pythagorean norm split also keeps the comparison
direction norm below the actual search-direction norm. -/
private lemma pythagoreanComparisonNorm_le
    {d y : Point n}
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    ‖y‖ ≤ ‖d‖ := by
  -- The comparison direction is the other Pythagorean component of the actual direction.
  nlinarith [sq_nonneg ‖d - y‖, norm_nonneg y, norm_nonneg d, hPythag]

/-- Helper for Chapter12 Lemma 12.7.2: if the minimum-norm comparison direction is controlled
by a small residual, then the nullspace gap keeps at least half of the original norm lower
bound. -/
private lemma selectedTailGapNormLowerBoundOfSmallResidual
    {γ η : ℝ} {d y : Point n}
    (hγ_pos : 0 < γ)
    (hNormLower : η ≤ ‖d‖)
    (hResidualSmall : γ * ‖y‖ ≤ γ * (η / 2))
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    η / 2 ≤ ‖d - y‖ := by
  have hyHalf : ‖y‖ ≤ η / 2 := by
    nlinarith
  -- Once `y` is at most half of the ambient norm lower bound, the Pythagorean split pushes the
  -- remaining gap above `η / 2`.
  by_cases hηNonpos : η ≤ 0
  · have hHalfNonpos : η / 2 ≤ 0 := by nlinarith
    exact le_trans hHalfNonpos (norm_nonneg _)
  · have hη_pos : 0 < η := lt_of_not_ge hηNonpos
    have hNormSq : η ^ (2 : ℕ) ≤ ‖d‖ ^ (2 : ℕ) := by
      nlinarith [hNormLower, norm_nonneg d]
    by_contra hGapSmall
    have hGapLt : ‖d - y‖ < η / 2 := lt_of_not_ge hGapSmall
    have hNormSqUpper : ‖d‖ ^ (2 : ℕ) < η ^ (2 : ℕ) := by
      nlinarith [hGapLt, hyHalf, hη_pos, norm_nonneg y, norm_nonneg (d - y), hPythag]
    exact (not_lt_of_ge hNormSq) hNormSqUpper

/-- Helper for Chapter12 Lemma 12.7.2: nullspace curvature plus a small minimum-norm
comparison direction gives a uniform lower bound on the quadratic term `dᵀ B d`. -/
private lemma quadraticLowerBound_of_nullspaceGap
    {B : Point n →L[ℝ] Point n} {δ M η D : ℝ} {d y : Point n}
    (hδ_pos : 0 < δ)
    (hη_pos : 0 < η)
    (hCurv :
      δ * ‖d - y‖ ^ (2 : ℕ) ≤ inner ℝ (d - y) (B (d - y)))
    (hOpNorm : ‖B‖ ≤ M)
    (hNormUpper : ‖d‖ ≤ D)
    (hGapUpper : ‖d - y‖ ≤ D)
    (hGapLower : η / 2 ≤ ‖d - y‖)
    (hErrorSmall : 2 * M * D * ‖y‖ ≤ δ * η ^ (2 : ℕ) / 8) :
    δ * η ^ (2 : ℕ) / 8 ≤ inner ℝ d (B d) := by
  let z : Point n := d - y
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg B) hOpNorm
  have hSplit : d = z + y := by
    dsimp [z]
    rw [sub_add_cancel]
  have hExpand :
      inner ℝ d (B d) =
        inner ℝ z (B z) + inner ℝ z (B y) + inner ℝ y (B d) := by
    -- Rewrite `d = z + y` once and isolate the two error terms involving `y`.
    calc
      inner ℝ d (B d) = inner ℝ (z + y) (B d) := by rw [hSplit]
      _ = inner ℝ z (B d) + inner ℝ y (B d) := by rw [inner_add_left]
      _ = inner ℝ z (B z + B y) + inner ℝ y (B d) := by rw [hSplit, map_add]
      _ = inner ℝ z (B z) + inner ℝ z (B y) + inner ℝ y (B d) := by
            rw [inner_add_right]
  have hCross1Abs : |inner ℝ z (B y)| ≤ M * D * ‖y‖ := by
    calc
      |inner ℝ z (B y)| ≤ ‖z‖ * ‖B y‖ := by
        simpa using abs_real_inner_le_norm z (B y)
      _ ≤ ‖z‖ * (‖B‖ * ‖y‖) := by
            gcongr
            exact B.le_opNorm y
      _ ≤ ‖z‖ * (M * ‖y‖) := by
            gcongr
      _ = M * ‖z‖ * ‖y‖ := by ring
      _ ≤ M * D * ‖y‖ := by
            gcongr
  have hCross2Abs : |inner ℝ y (B d)| ≤ M * D * ‖y‖ := by
    calc
      |inner ℝ y (B d)| ≤ ‖y‖ * ‖B d‖ := by
        simpa using abs_real_inner_le_norm y (B d)
      _ ≤ ‖y‖ * (‖B‖ * ‖d‖) := by
            gcongr
            exact B.le_opNorm d
      _ ≤ ‖y‖ * (M * ‖d‖) := by
            gcongr
      _ = M * ‖d‖ * ‖y‖ := by ring
      _ ≤ M * D * ‖y‖ := by
            gcongr
  have hCross1Lower : -(M * D * ‖y‖) ≤ inner ℝ z (B y) := by
    exact neg_le_of_abs_le hCross1Abs
  have hCross2Lower : -(M * D * ‖y‖) ≤ inner ℝ y (B d) := by
    exact neg_le_of_abs_le hCross2Abs
  have hCurvHalf : δ * η ^ (2 : ℕ) / 4 ≤ inner ℝ z (B z) := by
    -- The nullspace curvature lower bound applies to the gap, and `‖z‖ ≥ η / 2` upgrades it
    -- to a tail-uniform quadratic lower bound.
    have hGapSq : (η / 2) ^ (2 : ℕ) ≤ ‖z‖ ^ (2 : ℕ) := by
      nlinarith [hGapLower, norm_nonneg z, hη_pos]
    nlinarith [hCurv, hGapSq, hδ_pos]
  -- The two cross terms are absorbed by the chosen smallness condition on `‖y‖`.
  calc
    δ * η ^ (2 : ℕ) / 8
        ≤ inner ℝ z (B z) - 2 * M * D * ‖y‖ := by
            nlinarith [hCurvHalf, hErrorSmall]
    _ ≤ inner ℝ d (B d) := by
          rw [hExpand]
          nlinarith [hCross1Lower, hCross2Lower]

/-- Helper for Chapter12 Lemma 12.7.2: at every stage, the Fletcher multiplier term in the
fixed-`σ̄` penalty value is controlled by the current objective gradient and the recorded
stage-feasible search direction. -/
private lemma abs_dot_fletcherMultiplierEstimate_constraint_le_gradient_mul_searchDirection
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintValue :
      ∀ k : ℕ, method.constraintValue k = problem.constraintVector (method.iterate k))
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {k : ℕ} (hk : 1 ≤ k) :
    |dotProduct
        (fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate k))
        (problem.constraintVector (method.iterate k))|
      ≤
        ‖gradient problem.objective (method.iterate k)‖ *
          ‖method.searchDirection k‖ := by
  let x := method.iterate k
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let g : Point n := gradient problem.objective x
  let lam : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let y : Point n := Matrix.toEuclideanLin (A x * pseudoinverseField x) g
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix
      problem x] using hPseudoInv x
  have hSearchFeasible :
      method.stageFeasible k (method.searchDirection k) :=
    searchDirection_stageFeasible method hk
  have hConstraintEq :
      problem.constraintVector x =
        -Matrix.toEuclideanLin ((A x).transpose) (method.searchDirection k) := by
    -- Stage feasibility rewrites the current constraint vector as the Jacobian action of the
    -- recorded search direction.
    have hFeasibleEq :
        method.searchDirection k ∈
          equalitySmoothExactPenaltyFeasibleSet
            A
            (fun _ : Point n ↦ problem.constraintVector x)
            x := by
      simpa [x, A, hConstraintValue k] using
        (stageFeasible_iff_matrixFeasible problem method hConstraintJacobian k
          (method.searchDirection k)).1
          hSearchFeasible
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff] at hFeasibleEq
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_comm] using hFeasibleEq
  have hImageEq :
      Matrix.toEuclideanLin (A x) lam = y := by
    -- `A(x) λ(x)` is the orthogonal projection of the gradient onto `range A(x)`.
    dsimp [lam, y, g]
    rw [fletcherMultiplierEstimate1023_apply, toEuclideanLin_mul_apply]
  have hAdjointDiff :
      Matrix.toEuclideanLin ((A x).transpose) (g - y) = 0 := by
    -- The Penrose identities make the residual `g - A(x) λ(x)` orthogonal to `range A(x)`.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (g - y)
          = Matrix.toEuclideanLin ((A x).transpose) g -
              Matrix.toEuclideanLin ((A x).transpose) y := by
                simp [y]
      _ = Matrix.toEuclideanLin ((A x).transpose) g -
            Matrix.toEuclideanLin ((A x).transpose * (A x * pseudoinverseField x)) g := by
              rw [toEuclideanLin_mul_apply]
      _ = 0 := by
            have hMul :
                (A x).transpose * (A x * pseudoinverseField x) = (A x).transpose := by
              calc
                (A x).transpose * (A x * pseudoinverseField x)
                    = ((A x).transpose * A x) * pseudoinverseField x := by
                        rw [Matrix.mul_assoc]
                _ = (A x).transpose := by
                      rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
            rw [hMul]
            simp
  have hDiffOrth :
      g - y ∈ (Matrix.toEuclideanLin (A x)).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases hw with ⟨z, rfl⟩
    have hDot :
        dotProduct (Matrix.toEuclideanLin (A x) z) (g - y) =
          dotProduct z (Matrix.toEuclideanLin ((A x).transpose) (g - y)) :=
      dotProduct_toEuclideanLin_eq_transpose (A x) z (g - y)
    rw [hAdjointDiff] at hDot
    rw [dotProduct_eq_inner_right] at hDot
    simpa [real_inner_comm] using hDot
  have hyRange : y ∈ (Matrix.toEuclideanLin (A x)).range := by
    refine ⟨lam, ?_⟩
    simpa [hImageEq]
  have hInnerZero : inner ℝ y (g - y) = 0 := by
    -- The projected component and the orthogonal residual form a Pythagorean decomposition.
    have hInnerZero' : inner ℝ (g - y) y = 0 :=
      Submodule.inner_left_of_mem_orthogonal hyRange hDiffOrth
    simpa [real_inner_comm] using hInnerZero'
  have hNormLE : ‖y‖ ≤ ‖g‖ := by
    have hNormSq :
        ‖g‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by
      calc
        ‖g‖ ^ (2 : ℕ) = ‖y + (g - y)‖ ^ (2 : ℕ) := by simp
        _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y (g - y) + ‖g - y‖ ^ (2 : ℕ) := by
              simpa using norm_add_sq_real y (g - y)
        _ = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
    nlinarith [sq_nonneg ‖g - y‖, norm_nonneg y, norm_nonneg g, hNormSq]
  have hDotRewrite :
      dotProduct lam (problem.constraintVector x) =
        -dotProduct y (method.searchDirection k) := by
    -- Replace the constraint vector by the stage-feasibility identity and move the Jacobian
    -- action across the Euclidean dot product.
    have hConstraintEqOfLp :
        (problem.constraintVector x).ofLp =
          -((Matrix.toEuclideanLin ((A x).transpose) (method.searchDirection k)).ofLp) := by
      exact congrArg (fun v : LagrangeNewtonMultiplier m ↦ v.ofLp) hConstraintEq
    calc
      dotProduct lam (problem.constraintVector x)
          = lam.ofLp ⬝ᵥ (problem.constraintVector x).ofLp := rfl
      _ = lam.ofLp ⬝ᵥ
            -((Matrix.toEuclideanLin ((A x).transpose) (method.searchDirection k)).ofLp) := by
              rw [hConstraintEqOfLp]
      _ = -dotProduct lam
            (Matrix.toEuclideanLin ((A x).transpose) (method.searchDirection k)) := by
              change
                lam.ofLp ⬝ᵥ
                    -((Matrix.toEuclideanLin ((A x).transpose)
                      (method.searchDirection k)).ofLp)
                  =
                    -(lam.ofLp ⬝ᵥ
                      (Matrix.toEuclideanLin ((A x).transpose)
                        (method.searchDirection k)).ofLp)
              exact dotProduct_neg _ _
      _ = -dotProduct (Matrix.toEuclideanLin (A x) lam) (method.searchDirection k) := by
            rw [dotProduct_toEuclideanLin_eq_transpose]
      _ = -dotProduct y (method.searchDirection k) := by rw [hImageEq]
  calc
    |dotProduct
        (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
        (problem.constraintVector x)|
        = |dotProduct y (method.searchDirection k)| := by
            rw [hDotRewrite]
            simp
    _ ≤ ‖y‖ * ‖method.searchDirection k‖ := by
          simpa [dotProduct_eq_inner_right, real_inner_comm] using
            abs_real_inner_le_norm y (method.searchDirection k)
    _ ≤ ‖g‖ * ‖method.searchDirection k‖ := by
          gcongr

/-- Helper for Chapter12 Lemma 12.7.2: on a selected active tail, either the penalty term is
already uniformly large or the small-residual branch forces a nullspace-curvature lower bound.
In both cases the fixed-`σ̄` stage slope owner stays uniformly positive. -/
private lemma selectedTailUniformStageSlopeGap
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hConstraintValue :
      ∀ k : ℕ, method.constraintValue k = problem.constraintVector (method.iterate k))
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {δ η σbar : ℝ}
    (hδ : 0 < δ)
    (hη : 0 < η)
    (hσbar : 0 < σbar)
    {κ : ℕ → ℕ} {xBar : Point n} {dBar : Point n} {BBar : Point n →L[ℝ] Point n}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hxTail : Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar))
    (hdTail : Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds dBar))
    (hBTail : Tendsto (fun t : ℕ ↦ method.hessianOperator (κ t)) atTop (nhds BBar))
    (hNormLower : ∀ t : ℕ, η ≤ ‖method.searchDirection (κ t)‖)
    (hPenaltyLower :
      ∀ t : ℕ,
        (1 / 4 : ℝ) * σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) *
            (inner ℝ
                (method.searchDirection (κ t))
                (method.hessianOperator (κ t) (method.searchDirection (κ t))) +
              σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ)))
    (hNullspaceCurvatureActual :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d)) :
    ∃ ν > 0, ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
      ν ≤
        (1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection (κ t))
              (method.hessianOperator (κ t) (method.searchDirection (κ t))) +
            σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ)) := by
  rcases
      selectedTailMinimumNormDirectionResidualBound
        problem
        method
        hConstraintC1
        hConstraintJacobian
        hConstraintValue
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        hσbar
        hκPos
        hxTail with
    ⟨γ, hγ_pos, Kγ, hComparisonTail⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κ t))
        hdTail with
    ⟨D, hD_pos, KD, hDirectionBound⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.hessianOperator (κ t))
        hBTail with
    ⟨M, hM_pos, KM, hHessianBound⟩
  let ε : ℝ := min (η / 2) (δ * η ^ (2 : ℕ) / (16 * M * D))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min ?_ ?_
    · positivity
    · positivity
  let νCurv : ℝ := δ * η ^ (2 : ℕ) / 16
  let νPenalty : ℝ := (1 / 4 : ℝ) * σbar * (γ * ε) ^ (2 : ℕ)
  let ν : ℝ := min νCurv νPenalty
  have hν_pos : 0 < ν := by
    dsimp [ν, νCurv, νPenalty]
    refine lt_min ?_ ?_
    · positivity
    · positivity
  refine ⟨ν, hν_pos, max Kγ (max KD KM), ?_⟩
  intro t ht
  have htγ : Kγ ≤ t := le_trans (Nat.le_max_left _ _) ht
  have htD : KD ≤ t := by
    exact
      le_trans
        (le_trans (Nat.le_max_left KD KM) (Nat.le_max_right Kγ (max KD KM)))
        ht
  have htM : KM ≤ t := by
    exact
      le_trans
        (le_trans (Nat.le_max_right KD KM) (Nat.le_max_right Kγ (max KD KM)))
        ht
  rcases hComparisonTail htγ with ⟨y, hy, hMinOn, hResidual, hGapNull, hPythag⟩
  let stageGap : ℝ :=
    (1 / 2 : ℝ) *
      (inner ℝ
          (method.searchDirection (κ t))
          (method.hessianOperator (κ t) (method.searchDirection (κ t))) +
        σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ))
  have hStageGapPenalty :
      (1 / 4 : ℝ) * σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) ≤
        stageGap := by
    simpa [stageGap] using hPenaltyLower t
  by_cases hConstraintSmall :
      ‖problem.constraintVector (method.iterate (κ t))‖ ≤ γ * ε
  · have hySmall : ‖y‖ ≤ ε := by
      nlinarith
    have hResidualHalf :
        γ * ‖y‖ ≤ γ * (η / 2) := by
      have hε_half : ε ≤ η / 2 := min_le_left _ _
      nlinarith
    have hGapLower :
        η / 2 ≤ ‖method.searchDirection (κ t) - y‖ := by
      -- The small-residual branch pushes at least half of the direction norm into the
      -- nullspace gap.
      exact
        selectedTailGapNormLowerBoundOfSmallResidual
          hγ_pos
          (hNormLower t)
          hResidualHalf
          hPythag
    have hErrorSmall :
        2 * M * D * ‖y‖ ≤ δ * η ^ (2 : ℕ) / 8 := by
      have hε_err : ε ≤ δ * η ^ (2 : ℕ) / (16 * M * D) := min_le_right _ _
      have hScalePos : 0 < 16 * M * D := by positivity
      have hε_scaled' :
          (16 * M * D) * ε ≤ (16 * M * D) * (δ * η ^ (2 : ℕ) / (16 * M * D)) :=
        mul_le_mul_of_nonneg_left hε_err hScalePos.le
      have hε_scaled : 16 * M * D * ε ≤ δ * η ^ (2 : ℕ) := by
        calc
          16 * M * D * ε ≤ (16 * M * D) * (δ * η ^ (2 : ℕ) / (16 * M * D)) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hε_scaled'
          _ = δ * η ^ (2 : ℕ) := by
            field_simp [hScalePos.ne']
      have hyScaled : 2 * M * D * ‖y‖ ≤ 2 * M * D * ε := by
        gcongr
      nlinarith [hyScaled, hε_scaled]
    have hCurv :
        δ * ‖method.searchDirection (κ t) - y‖ ^ (2 : ℕ) ≤
          inner ℝ
            (method.searchDirection (κ t) - y)
            (method.hessianOperator (κ t) (method.searchDirection (κ t) - y)) :=
      hNullspaceCurvatureActual
        (κ t)
        (hκPos t)
        (method.searchDirection (κ t) - y)
        hGapNull
    have hQuadratic :
        δ * η ^ (2 : ℕ) / 8 ≤
          inner ℝ
            (method.searchDirection (κ t))
            (method.hessianOperator (κ t) (method.searchDirection (κ t))) := by
      -- Use the nullspace gap decomposition together with boundedness of the Hessian and the
      -- actual search direction to absorb the comparison-direction error.
      exact
        quadraticLowerBound_of_nullspaceGap
          hδ
          hη
          hCurv
          (hHessianBound htM)
          (hDirectionBound htD)
          (le_trans (pythagoreanGapNorm_le hPythag) (hDirectionBound htD))
          hGapLower
          hErrorSmall
    have hStageGapCurv : νCurv ≤ stageGap := by
      have hPenaltyNonneg :
          0 ≤ σbar * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) := by
        positivity
      dsimp [stageGap, νCurv]
      nlinarith
    exact le_trans (min_le_left _ _) hStageGapCurv
  · have hConstraintLarge :
      γ * ε < ‖problem.constraintVector (method.iterate (κ t))‖ := by
      exact lt_of_not_ge hConstraintSmall
    have hConstraintLargeSq :
        (γ * ε) ^ (2 : ℕ) ≤
          ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) := by
      have hγε_nonneg : 0 ≤ γ * ε := by positivity
      nlinarith [hConstraintLarge.le, hγε_nonneg,
        norm_nonneg (problem.constraintVector (method.iterate (κ t)))]
    have hStageGapPenaltyLarge : νPenalty ≤ stageGap := by
      dsimp [νPenalty]
      nlinarith [hStageGapPenalty, hConstraintLargeSq, hσbar]
    exact le_trans (min_le_right _ _) hStageGapPenaltyLarge

/-- Helper for Chapter12 Lemma 12.7.2: on a completely active run, the remaining work is to
rule out a bad subsequence of actual search directions with norms bounded away from `0`. -/
private lemma actualSearchDirectionNorm_tendsto_zero_of_noTermination
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hSubproblemObjective :
      ∀ k : ℕ, ∀ d : Point n,
        (method.sqpSubproblem k).objective d.ofLp =
          sqpSubproblemObjective
            (gradient problem.objective (method.iterate k))
            (method.hessianOperator k)
            d)
    (hConstraintValue :
      ∀ k : ℕ, method.constraintValue k = problem.constraintVector (method.iterate k))
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem method k i (method.sigma k i))
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.sourceIterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    (hPenaltyStabilizes : ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt method k')
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Tendsto (fun k : ℕ ↦ ‖method.searchDirection k‖) atTop (nhds (0 : ℝ)) := by
  by_contra hNot
  rcases
      badSubsequenceWithConvergentStageData
        method
        hPenaltyStabilizes
        hNot
        hx_bounded
        hd_bounded
        hB_bounded
        hNoTermination with
    ⟨η, hη, σbar, hσbar, κ, xBar, dBar, BBar, βBar, hκMono, hκPos, hxTail, hdTail, hBTail,
      hβTail, hNormLower, hSigmaTail⟩
  have hAcceptedSigmaTail :
      ∀ t : ℕ,
        method.sigma (κ t) (method.acceptedInnerIndex (κ t)) = σbar := by
    intro t
    simpa [PowellYuanMethod.acceptedPenaltyParameter_eq] using hSigmaTail t
  rcases
      selectedTailMinimumNormDirectionResidualBound
        problem
        method
        hConstraintC1
        hConstraintJacobian
        hConstraintValue
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        hσbar
        hκPos
        hxTail with
    ⟨γ, hγ_pos, Kγ, hComparisonTail⟩
  rcases hPenaltyStabilizes with ⟨kσ, hkσ, hStableSigma⟩
  have hκ_ge_self : ∀ t : ℕ, t ≤ κ t := self_le_of_strictMono_nat hκMono
  have hSigmaAnchor :
      sourcePenaltyParameter method kσ 0 = σbar := by
    let t0 : ℕ := kσ
    have ht0_ge : kσ ≤ κ t0 := hκ_ge_self t0
    have hNoUpToκ :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ t0 ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hSourceEq :
        sourcePenaltyParameter method (κ t0) (method.acceptedInnerIndex (κ t0)) =
          method.sigma (κ t0) (method.acceptedInnerIndex (κ t0)) :=
      sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method (hκPos t0) hNoUpToκ
    have hNoPast :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j < κ t0 ∧ method.terminatedAt j := by
      intro hPast
      rcases hPast with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hIndex :
        IsSourcePenaltyParameterIndex method (κ t0) (method.acceptedInnerIndex (κ t0)) := by
      simp [IsSourcePenaltyParameterIndex, hNoPast, hNoTermination (κ t0) (hκPos t0)]
    calc
      sourcePenaltyParameter method kσ 0
          = sourcePenaltyParameter method (κ t0) (method.acceptedInnerIndex (κ t0)) := by
              symm
              exact
                hStableSigma.eventually_eq
                  (κ t0)
                  ht0_ge
                  (method.acceptedInnerIndex (κ t0))
                  hIndex
      _ = method.sigma (κ t0) (method.acceptedInnerIndex (κ t0)) := hSourceEq
      _ = σbar := hAcceptedSigmaTail t0
  have hAcceptedSigmaGlobal :
      ∀ k : ℕ, kσ ≤ k →
        method.sigma k (method.acceptedInnerIndex k) = σbar := by
    intro k hk
    have hk_ge1 : 1 ≤ k := le_trans hkσ hk
    have hNoUpToK :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hNoPast :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j := by
      intro hPast
      rcases hPast with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hIndex :
        IsSourcePenaltyParameterIndex method k (method.acceptedInnerIndex k) := by
      simp [IsSourcePenaltyParameterIndex, hNoPast, hNoTermination k hk_ge1]
    have hSourceEq :
        sourcePenaltyParameter method k (method.acceptedInnerIndex k) =
          method.sigma k (method.acceptedInnerIndex k) :=
      sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method hk_ge1 hNoUpToK
    calc
      method.sigma k (method.acceptedInnerIndex k)
          = sourcePenaltyParameter method k (method.acceptedInnerIndex k) := hSourceEq.symm
      _ = sourcePenaltyParameter method kσ 0 :=
            hStableSigma.eventually_eq k hk (method.acceptedInnerIndex k) hIndex
      _ = σbar := hSigmaAnchor
  let Psigma : ℕ → ℝ := fun k : ℕ ↦
    fletcherSimpleSmoothExactPenaltyFunction
      problem.objective
      problem.constraintVector
      pseudoinverseField
      σbar
      (method.iterate k)
  have hPsigmaDrop :
      ∀ k : ℕ, kσ ≤ k →
        Psigma (k + 1) ≤
          Psigma k +
            method.μ * method.stepSizeAt k *
              method.phiDerivAtZero k (method.acceptedInnerIndex k) := by
    intro k hk
    have hk_ge1 : 1 ≤ k := le_trans hkσ hk
    have hTransport :=
      selectedTailAcceptedSufficientDecreaseTransport
        problem
        method
        pseudoinverseField
        hPhi
        hNoTermination
        (κ := fun t : ℕ ↦ kσ + t)
        (σbar := σbar)
        (hκPos := fun t : ℕ ↦ le_trans hkσ (Nat.le_add_right kσ t))
        (hAcceptedSigmaTail := by
          intro t
          exact hAcceptedSigmaGlobal (kσ + t) (Nat.le_add_right kσ t))
        (k - kσ)
    have hk_eq : kσ + (k - kσ) = k := Nat.add_sub_of_le hk
    have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk_ge1
    -- Rewrite the transported accepted decrease into the fixed scalar owner `Psigma`.
    dsimp [Psigma]
    rw [smoothExactPenaltyTrialPath_eq, smoothExactPenaltyTrialPath_eq] at hTransport
    rw [fletcherSimpleSmoothExactPenaltyFunction_apply, fletcherSimpleSmoothExactPenaltyFunction_apply]
    have hIterateSucc :
        method.iterate (k + 1) =
          method.iterate k + method.stepSizeAt k • method.searchDirection k := by
      simpa [powellYuanTrialPoint_eq] using method.iterate_succ_eq_trialPoint hk_ge1 hNotTerminated
    simpa [hk_eq, hIterateSucc, one_mul, zero_mul, zero_add, add_comm, add_left_comm, add_assoc,
      sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using hTransport
  have hPsigmaAntitoneTail :
      Antitone fun t : ℕ ↦ Psigma (kσ + t) := by
    refine antitone_nat_of_succ_le ?_
    intro t
    have hDrop := hPsigmaDrop (kσ + t) (Nat.le_add_right kσ t)
    have hk_ge1 : 1 ≤ kσ + t := le_trans hkσ (Nat.le_add_right kσ t)
    have hSlope :=
      acceptedSlope_atFixedSigmaTail
        problem
        method
        hSigmaAdmissible
        hNoTermination
        hkσ
        (Nat.le_add_right kσ t)
        (fun l hl ↦ by
          rw [hAcceptedSigmaGlobal l hl, hSigmaAnchor.symm])
    have hDerivNonpos :
        method.phiDerivAtZero (kσ + t) (method.acceptedInnerIndex (kσ + t)) ≤ 0 := by
      rcases hSlope with ⟨hSlopeMain, hSlopeAux⟩
      have hResidualNonneg :
          0 ≤
            (1 / 4 : ℝ) * σbar *
              ‖problem.constraintVector (method.iterate (kσ + t))‖ ^ (2 : ℕ) := by
        positivity
      nlinarith
    have hStepNonneg :
        0 ≤ method.stepSizeAt (kσ + t) := by
      exact
        (stepSizeAt_nonneg_le_one_of_not_terminated
          method
          hk_ge1
          (hNoTermination (kσ + t) hk_ge1)).1
    have hExtraNonpos :
        method.μ * method.stepSizeAt (kσ + t) *
            method.phiDerivAtZero (kσ + t) (method.acceptedInnerIndex (kσ + t)) ≤ 0 := by
      have hμ_nonneg : 0 ≤ method.μ := method.toPowellYuanMethod.mu_mem.1.le
      have hμStepNonneg : 0 ≤ method.μ * method.stepSizeAt (kσ + t) :=
        mul_nonneg hμ_nonneg hStepNonneg
      have hMulNonpos :
          (method.μ * method.stepSizeAt (kσ + t)) *
              method.phiDerivAtZero (kσ + t) (method.acceptedInnerIndex (kσ + t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμStepNonneg hDerivNonpos
      simpa [mul_assoc] using hMulNonpos
    have hDrop' :
        Psigma (kσ + t + 1) ≤
          Psigma (kσ + t) +
            method.μ * method.stepSizeAt (kσ + t) *
              method.phiDerivAtZero (kσ + t) (method.acceptedInnerIndex (kσ + t)) := by
      simpa [Nat.add_assoc] using hDrop
    exact le_trans hDrop' <| by nlinarith
  have hPsigmaAntitoneActual :
      ∀ {u v : ℕ}, kσ ≤ u → u ≤ v → Psigma v ≤ Psigma u := by
    intro u v hu hv
    have huEq : u = kσ + (u - kσ) := (Nat.add_sub_of_le hu).symm
    have hvEq : v = kσ + (v - kσ) := (Nat.add_sub_of_le (le_trans hu hv)).symm
    have hSub : u - kσ ≤ v - kσ := Nat.sub_le_sub_right hv kσ
    rw [huEq, hvEq]
    exact hPsigmaAntitoneTail hSub
  have hSelectedAntitone :
      Antitone fun t : ℕ ↦ Psigma (κ (t + kσ)) := by
    intro a b hab
    exact
      hPsigmaAntitoneActual
        (by
          calc
            kσ ≤ a + kσ := Nat.le_add_left kσ a
            _ ≤ κ (a + kσ) := hκ_ge_self (a + kσ))
        (hκMono.monotone (Nat.add_le_add_right hab kσ))
  let κShift : ℕ → ℕ := fun t : ℕ ↦ κ (kσ + t)
  have hκShiftPos : ∀ t : ℕ, 1 ≤ κShift t := by
    intro t
    simpa [κShift, Nat.add_comm] using hκPos (t + kσ)
  have hxShift :
      Tendsto (fun t : ℕ ↦ method.iterate (κShift t)) atTop (nhds xBar) := by
    convert hxTail.comp (tendsto_add_atTop_nat kσ) using 1
    funext t
    simp [Function.comp, κShift, Nat.add_comm]
  have hdShift :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κShift t)) atTop (nhds dBar) := by
    convert hdTail.comp (tendsto_add_atTop_nat kσ) using 1
    funext t
    simp [Function.comp, κShift, Nat.add_comm]
  have hBShift :
      Tendsto (fun t : ℕ ↦ method.hessianOperator (κShift t)) atTop (nhds BBar) := by
    convert hBTail.comp (tendsto_add_atTop_nat kσ) using 1
    funext t
    simp [Function.comp, κShift, Nat.add_comm]
  have hNormLowerShift : ∀ t : ℕ, η ≤ ‖method.searchDirection (κShift t)‖ := by
    intro t
    simpa [κShift, Nat.add_comm] using hNormLower (t + kσ)
  have hNullspaceCurvatureActual :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d) :=
    nullspaceCurvature_actual_of_noTermination method hδ hNullspaceCurvature hNoTermination
  have hPenaltyLowerShift :
      ∀ t : ℕ,
        (1 / 4 : ℝ) * σbar * ‖problem.constraintVector (method.iterate (κShift t))‖ ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) *
            (inner ℝ
                (method.searchDirection (κShift t))
                (method.hessianOperator (κShift t) (method.searchDirection (κShift t))) +
              σbar * ‖problem.constraintVector (method.iterate (κShift t))‖ ^ (2 : ℕ)) := by
    intro t
    have hSlope :=
      acceptedSlope_atFixedSigmaTail
        problem
        method
        hSigmaAdmissible
        hNoTermination
        hkσ
        (by
          calc
            kσ ≤ t + kσ := Nat.le_add_left kσ t
            _ ≤ κ (t + kσ) := hκ_ge_self (t + kσ))
        (fun l hl ↦ by rw [hAcceptedSigmaGlobal l hl, hSigmaAnchor.symm])
    rcases hSlope with ⟨_hSlopeMain, hSlopeAux⟩
    simpa [κShift, Nat.add_comm, hSigmaAnchor] using hSlopeAux
  rcases
      selectedTailUniformStageSlopeGap
        problem
        method
        hConstraintC1
        hConstraintValue
        hConstraintJacobian
        pseudoinverseField
        hPseudoInv
        hA_fullColumnRank
        hδ
        hη
        hσbar
        hκShiftPos
        hxShift
        hdShift
        hBShift
        hNormLowerShift
        hPenaltyLowerShift
        hNullspaceCurvatureActual with
    ⟨ν, hν, Kν, hStageGap⟩
  -- Route correction: the fixed-`σ̄` scalar owner is now globally identified on the stabilized
  -- tail, and the selected bad tail inherits its antitone penalty trace from the actual stage
  -- sequence. The coercive selected-tail gap `ν` is now available on the shifted subsequence
  -- `κShift`, so the unresolved frontier is only the scalar-drop limit `βBar = 0` and the
  -- predecessor-trial mean-value transport.
  let Psel : ℕ → ℝ := fun t : ℕ ↦ Psigma (κShift t)
  have hPselAntitone : Antitone Psel := by
    -- The shifted selected tail inherits antitonicity from the stabilized selected sequence.
    simpa [Psel, κShift, Nat.add_comm] using hSelectedAntitone
  have hObjectiveShift :
      Tendsto
        (fun t : ℕ ↦ problem.objective (method.iterate (κShift t)))
        atTop
        (nhds (problem.objective xBar)) := by
    -- Continuity of the objective transports the selected-tail iterate limit to the penalty base
    -- value appearing in `Psigma`.
    exact hObjectiveC1.continuous.continuousAt.tendsto.comp hxShift
  have hGradientShift :
      Tendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κShift t)))
        atTop
        (nhds (gradient problem.objective xBar)) := by
    -- The selected-tail multiplier estimate is controlled by the continuous gradient field.
    exact (objectiveGradient_continuous problem hObjectiveC1).continuousAt.tendsto.comp hxShift
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κShift t)))
        hGradientShift with
    ⟨G, hG_pos, KG, hGradientBound⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ method.searchDirection (κShift t))
        hdShift with
    ⟨D, hD_pos, KD, hDirectionBound⟩
  have hObjectiveLower :
      ∀ᶠ t : ℕ in atTop,
        problem.objective xBar - 1 ≤ problem.objective (method.iterate (κShift t)) := by
    have hLower :
        problem.objective xBar - 1 < problem.objective xBar := by
      linarith
    filter_upwards [(tendsto_order.1 hObjectiveShift).1 _ hLower] with t ht
    exact ht.le
  have hPselLower :
      ∀ᶠ t : ℕ in atTop,
        problem.objective xBar - 1 - G * D ≤ Psel t := by
    filter_upwards [hObjectiveLower, eventually_ge_atTop (max KG KD)] with t hObjective ht
    have htG : KG ≤ t := le_trans (Nat.le_max_left _ _) ht
    have htD : KD ≤ t := le_trans (Nat.le_max_right _ _) ht
    have hDotAbs :=
      abs_dot_fletcherMultiplierEstimate_constraint_le_gradient_mul_searchDirection
        problem
        method
        hConstraintValue
        hConstraintJacobian
        pseudoinverseField
        hPseudoInv
        (hκShiftPos t)
    have hPenaltyNonneg :
        0 ≤
          ((1 / 2 : ℝ) * σbar) *
            ‖problem.constraintVector (method.iterate (κShift t))‖ ^ (2 : ℕ) := by
      positivity
    have hDotLower :
        -(‖gradient problem.objective (method.iterate (κShift t))‖ *
            ‖method.searchDirection (κShift t)‖) ≤
          -dotProduct
            (fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κShift t)))
            (problem.constraintVector (method.iterate (κShift t))) := by
      have hDotUpper :
          dotProduct
              (fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (method.iterate (κShift t)))
              (problem.constraintVector (method.iterate (κShift t))) ≤
            ‖gradient problem.objective (method.iterate (κShift t))‖ *
              ‖method.searchDirection (κShift t)‖ := by
        exact le_trans (le_abs_self _) hDotAbs
      exact neg_le_neg hDotUpper
    have hGradDirBound :
        ‖gradient problem.objective (method.iterate (κShift t))‖ *
            ‖method.searchDirection (κShift t)‖ ≤
          G * D := by
      gcongr
      · exact hGradientBound htG
      · exact hDirectionBound htD
    dsimp [Psel, Psigma]
    rw [fletcherSimpleSmoothExactPenaltyFunction_apply]
    calc
      problem.objective xBar - 1 - G * D
          ≤
            problem.objective (method.iterate (κShift t)) -
              ‖gradient problem.objective (method.iterate (κShift t))‖ *
                ‖method.searchDirection (κShift t)‖ := by
              nlinarith [hObjective, hGradDirBound, hGradientBound htG, hDirectionBound htD]
      _ ≤
            problem.objective (method.iterate (κShift t)) -
              dotProduct
                (fletcherMultiplierEstimate1023
                  problem.objective
                  pseudoinverseField
                  (method.iterate (κShift t)))
                (problem.constraintVector (method.iterate (κShift t))) := by
              linarith
      _ ≤
            problem.objective (method.iterate (κShift t)) -
              dotProduct
                (fletcherMultiplierEstimate1023
                  problem.objective
                  pseudoinverseField
                  (method.iterate (κShift t)))
                (problem.constraintVector (method.iterate (κShift t))) +
              ((1 / 2 : ℝ) * σbar) *
                ‖problem.constraintVector (method.iterate (κShift t))‖ ^ (2 : ℕ) := by
              nlinarith [hPenaltyNonneg]
  have hPselTendsto :
      ∃ l : ℝ, Tendsto Psel atTop (nhds l) := by
    rcases tendsto_atTop_of_antitone hPselAntitone with hAtBot | ⟨l, hl⟩
    · rw [Filter.eventually_atTop] at hPselLower
      rcases hPselLower with ⟨KLower, hLowerTail⟩
      rw [tendsto_atTop_atBot_iff_of_antitone hPselAntitone] at hAtBot
      rcases hAtBot (problem.objective xBar - 1 - G * D - 1) with ⟨KBot, hBotTail⟩
      let T : ℕ := max KLower KBot
      have hLowerAt : problem.objective xBar - 1 - G * D ≤ Psel T :=
        hLowerTail T (Nat.le_max_left _ _)
      have hUpperAt : Psel T ≤ problem.objective xBar - 1 - G * D - 1 :=
        le_trans (hPselAntitone (Nat.le_max_right _ _)) hBotTail
      linarith
    · exact ⟨l, hl⟩
  rcases hPselTendsto with ⟨l, hPselTendsto⟩
  have hPselNextTendsto :
      Tendsto (fun t : ℕ ↦ Psel (t + 1)) atTop (nhds l) := by
    -- Shifting a convergent selected tail keeps the same scalar limit.
    exact hPselTendsto.comp (tendsto_add_atTop_nat 1)
  have hPselGapTendsto :
      Tendsto (fun t : ℕ ↦ Psel t - Psel (t + 1)) atTop (nhds (0 : ℝ)) := by
    -- Consecutive drops of a convergent selected penalty trace must vanish.
    simpa using hPselTendsto.sub hPselNextTendsto
  have hScaledStepLe :
      ∀ᶠ t : ℕ in atTop,
        method.μ * ν * method.stepSizeAt (κShift t) ≤ Psel t - Psel (t + 1) := by
    filter_upwards [eventually_ge_atTop Kν] with t ht
    have hκt_ge : kσ ≤ κShift t := by
      calc
        kσ ≤ kσ + t := Nat.le_add_right kσ t
        _ ≤ κ (kσ + t) := hκ_ge_self (kσ + t)
    have hDrop := hPsigmaDrop (κShift t) hκt_ge
    have hSlope :=
      acceptedSlope_atFixedSigmaTail
        problem
        method
        hSigmaAdmissible
        hNoTermination
        hkσ
        hκt_ge
        (fun l hl ↦ by
          rw [hAcceptedSigmaGlobal l hl, hSigmaAnchor.symm])
    rcases hSlope with ⟨hSlopeMain, _hSlopeAux⟩
    have hSlopeMainSigma :
        method.phiDerivAtZero (κShift t) (method.acceptedInnerIndex (κShift t)) ≤
          -((1 / 2 : ℝ) *
              (inner ℝ
                  (method.searchDirection (κShift t))
                  (method.hessianOperator (κShift t) (method.searchDirection (κShift t))) +
                σbar * ‖problem.constraintVector (method.iterate (κShift t))‖ ^ (2 : ℕ))) := by
      simpa [hSigmaAnchor] using hSlopeMain
    have hPhiLe :
        method.phiDerivAtZero (κShift t) (method.acceptedInnerIndex (κShift t)) ≤ -ν := by
      linarith [hSlopeMainSigma, hStageGap ht]
    have hStepNonneg :
        0 ≤ method.stepSizeAt (κShift t) := by
      exact
        (stepSizeAt_nonneg_le_one_of_not_terminated
          method
          (hκShiftPos t)
          (hNoTermination (κShift t) (hκShiftPos t))).1
    have hNextLe :
        Psel (t + 1) ≤ Psigma (κShift t + 1) := by
      dsimp [Psel, κShift]
      have hIdxLt : κShift t < κShift (t + 1) := by
        dsimp [κShift]
        exact hκMono (by simpa [Nat.add_assoc] using Nat.add_lt_add_left (Nat.lt_succ_self t) kσ)
      have hIdxLe : κShift t + 1 ≤ κShift (t + 1) := Nat.succ_le_of_lt hIdxLt
      have hkTail : kσ ≤ κShift t + 1 := by
        calc
          kσ ≤ κShift t := hκt_ge
          _ ≤ κShift t + 1 := Nat.le_succ _
      exact hPsigmaAntitoneActual hkTail hIdxLe
    have hDrop' :
        Psigma (κShift t + 1) ≤ Psel t - method.μ * ν * method.stepSizeAt (κShift t) := by
      dsimp [Psel, κShift] at hDrop ⊢
      have hMuStepNonneg :
          0 ≤ method.μ * method.stepSizeAt (κShift t) := by
        exact mul_nonneg method.toPowellYuanMethod.mu_mem.1.le hStepNonneg
      have hScaledPhiLe :
          method.μ * method.stepSizeAt (κShift t) *
              method.phiDerivAtZero (κShift t) (method.acceptedInnerIndex (κShift t)) ≤
            -(method.μ * ν * method.stepSizeAt (κShift t)) := by
        have hMulLe :=
          mul_le_mul_of_nonneg_left hPhiLe hMuStepNonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using hMulLe
      calc
        Psigma (κShift t + 1)
            ≤ Psigma (κShift t) +
                method.μ * method.stepSizeAt (κShift t) *
                  method.phiDerivAtZero (κShift t) (method.acceptedInnerIndex (κShift t)) := hDrop
        _ ≤ Psigma (κShift t) - method.μ * ν * method.stepSizeAt (κShift t) := by
              nlinarith [hScaledPhiLe]
    linarith
  have hScaledStepNonneg :
      ∀ᶠ t : ℕ in atTop, 0 ≤ method.μ * ν * method.stepSizeAt (κShift t) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hStepNonneg :
        0 ≤ method.stepSizeAt (κShift t) := by
      exact
        (stepSizeAt_nonneg_le_one_of_not_terminated
          method
          (hκShiftPos t)
          (hNoTermination (κShift t) (hκShiftPos t))).1
    have hMuNuNonneg : 0 ≤ method.μ * ν := by
      exact mul_nonneg method.toPowellYuanMethod.mu_mem.1.le hν.le
    exact mul_nonneg hMuNuNonneg hStepNonneg
  have hScaledStepTendsto :
      Tendsto
        (fun t : ℕ ↦ method.μ * ν * method.stepSizeAt (κShift t))
        atTop
        (nhds (0 : ℝ)) := by
    exact squeeze_zero' hScaledStepNonneg hScaledStepLe hPselGapTendsto
  have hStepShift :
      Tendsto
        (fun t : ℕ ↦ method.stepSizeAt (κShift t))
        atTop
        (nhds (0 : ℝ)) := by
    have hμν_pos : 0 < method.μ * ν := by
      exact mul_pos method.toPowellYuanMethod.mu_mem.1 hν
    have hUnscale :
        Tendsto
          (fun t : ℕ ↦ (method.μ * ν)⁻¹ * (method.μ * ν * method.stepSizeAt (κShift t)))
          atTop
          (nhds ((method.μ * ν)⁻¹ * 0)) := by
      exact tendsto_const_nhds.mul hScaledStepTendsto
    have hEqFun :
        (fun t : ℕ ↦ method.stepSizeAt (κShift t)) =
          fun t : ℕ ↦ (method.μ * ν)⁻¹ * (method.μ * ν * method.stepSizeAt (κShift t)) := by
      funext t
      calc
        method.stepSizeAt (κShift t)
            = 1 * method.stepSizeAt (κShift t) := by simp
        _ = ((method.μ * ν)⁻¹ * (method.μ * ν)) * method.stepSizeAt (κShift t) := by
              rw [inv_mul_cancel₀ hμν_pos.ne']
        _ = (method.μ * ν)⁻¹ * (method.μ * ν * method.stepSizeAt (κShift t)) := by ring
    rw [hEqFun]
    simpa using hUnscale
  rcases
      selectedTailPositiveAcceptedRefinement
        method
        hNoTermination
        hκShiftPos
        hStepShift with
    ⟨τ, hτ, hAcceptedPosTau⟩
  let predecessorStep : ℕ → ℝ := fun t : ℕ ↦
    method.beta
      (κShift (τ t))
      (method.acceptedInnerIndex (κShift (τ t)) - 1)
  have hPredecessorStepPos :
      ∀ t : ℕ, 0 < predecessorStep t := by
    intro t
    dsimp [predecessorStep]
    exact
      beta_pos_of_le_acceptedInnerIndex
        method
        (hκShiftPos (τ t))
        (hNoTermination (κShift (τ t)) (hκShiftPos (τ t)))
        (Nat.sub_le _ _)
  have hPredecessorStepTendsto :
      Tendsto predecessorStep atTop (nhds (0 : ℝ)) := by
    have hStepTau :
        Tendsto
          (fun t : ℕ ↦ method.stepSizeAt (κShift (τ t)))
          atTop
          (nhds (0 : ℝ)) := by
      exact hStepShift.comp hτ.tendsto_atTop
    have hPredecessorUpper :
        ∀ᶠ t : ℕ in atTop,
          predecessorStep t ≤ method.stepSizeAt (κShift (τ t)) / method.beta₁ := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp [predecessorStep]
      exact
        predecessorTrial_le_stepSizeAt_div_beta₁
          method
          (hκShiftPos (τ t))
          (hNoTermination (κShift (τ t)) (hκShiftPos (τ t)))
          (hAcceptedPosTau t)
    have hUpperTendsto :
        Tendsto
          (fun t : ℕ ↦ method.stepSizeAt (κShift (τ t)) / method.beta₁)
          atTop
          (nhds (0 : ℝ)) := by
      have hβ1_pos : 0 < method.beta₁ := method.beta₁_mem.1
      have hRescale :
          Tendsto
            (fun t : ℕ ↦ method.beta₁⁻¹ * method.stepSizeAt (κShift (τ t)))
            atTop
            (nhds (method.beta₁⁻¹ * 0)) := by
        exact tendsto_const_nhds.mul hStepTau
      have hEqFun :
          (fun t : ℕ ↦ method.stepSizeAt (κShift (τ t)) / method.beta₁) =
            fun t : ℕ ↦ method.beta₁⁻¹ * method.stepSizeAt (κShift (τ t)) := by
        funext t
        ring
      rw [hEqFun]
      simpa using hRescale
    exact
      squeeze_zero'
        (Filter.Eventually.of_forall fun t ↦ (hPredecessorStepPos t).le)
        hPredecessorUpper
        hUpperTendsto
  have hPredecessorLiveSigma :
      ∀ ⦃t i : ℕ⦄,
        i ≤ method.acceptedInnerIndex (κShift (τ t)) →
          method.sigma (κShift (τ t)) i = σbar := by
    intro t i hi
    -- Every live predecessor index on the refined selected tail inherits the fixed penalty
    -- value `σ̄` from the accepted index at the same stage.
    exact
      selectedTailSigma_eq_sigmaBar_on_liveIndices
        method
        hSigmaInnerLoop_eq_sigmaStart
        hNoTermination
        (κ := fun s : ℕ ↦ κShift (τ s))
        (σbar := σbar)
        (hκPos := fun s ↦ hκShiftPos (τ s))
        (hAcceptedSigmaTail := by
          intro s
          have hsTail : kσ ≤ κShift (τ s) := by
            calc
              kσ ≤ kσ + τ s := Nat.le_add_right kσ (τ s)
              _ ≤ κ (kσ + τ s) := hκ_ge_self (kσ + τ s)
          exact hAcceptedSigmaGlobal (κShift (τ s)) hsTail)
        hi
  have hPredecessorSigmaSlopeGap :
      ∀ᶠ t : ℕ in atTop,
        method.sigma
            (κShift (τ t))
            (method.acceptedInnerIndex (κShift (τ t)) - 1) = σbar ∧
          method.phiDerivAtZero
              (κShift (τ t))
              (method.acceptedInnerIndex (κShift (τ t)) - 1) ≤ -ν := by
    filter_upwards [eventually_ge_atTop Kν] with t ht
    let k := κShift (τ t)
    let j := method.acceptedInnerIndex k - 1
    have hk : 1 ≤ k := hκShiftPos (τ t)
    have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk
    have hj : j ≤ method.acceptedInnerIndex k := by
      dsimp [j]
      exact Nat.sub_le _ _
    have hSigma : method.sigma k j = σbar := by
      simpa [k, j] using hPredecessorLiveSigma (t := t) (i := j) hj
    have hSlope :=
      liveSlopeAtFixedSigma
        problem
        method
        hSigmaAdmissible
        hk
        hNotTerminated
        hj
        hSigma
    have hTauStage : Kν ≤ τ t := by
      exact le_trans ht (self_le_of_strictMono_nat hτ t)
    have hPhiLe : method.phiDerivAtZero k j ≤ -ν := by
      rcases hSlope with ⟨hSlopeMain, _hSlopeAux⟩
      linarith [hSlopeMain, hStageGap hTauStage]
    exact ⟨hSigma, hPhiLe⟩
  have hPredecessorTransport :
      ∀ t : ℕ,
        let k := κShift (τ t)
        let j := method.acceptedInnerIndex k - 1
        let β := method.beta k j
        method.phi k j β =
            smoothExactPenaltyTrialPath
              problem
              pseudoinverseField
              (method.iterate k)
              (method.searchDirection k)
              β
              σbar
              1 ∧
          method.phi k j 0 =
            smoothExactPenaltyTrialPath
              problem
              pseudoinverseField
              (method.iterate k)
              (method.searchDirection k)
              β
              σbar
              0 :=
    selectedTailPredecessorTrialTransport
      problem
      method
      pseudoinverseField
      hPhi
      (κ := fun s : ℕ ↦ κShift (τ s))
      (σbar := σbar)
      hPredecessorLiveSigma
  have hPredecessorProfileHasDerivAtZero :
      ∀ t : ℕ,
        let k := κShift (τ t)
        let j := method.acceptedInnerIndex k - 1
        let β := method.beta k j
        HasDerivAt
          (fun α : ℝ ↦
            smoothExactPenaltyTrialPath
              problem
              pseudoinverseField
              (method.iterate k)
              (method.searchDirection k)
              β
              σbar
              α)
          (β * method.phiDerivAtZero k j)
          0 :=
    selectedTailPredecessorTrialHasDerivAtZero
      problem
      method
      pseudoinverseField
      hPhi
      (κ := fun s : ℕ ↦ κShift (τ s))
      (σbar := σbar)
      hPredecessorLiveSigma
  have hProblemFullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)) := by
    intro x y₁ y₂ hEq
    have hEq' :
        method.constraintJacobian x y₁ = method.constraintJacobian x y₂ := by
      simpa [constraintJacobian_eq_constraintGradientMatrix problem method hConstraintJacobian x]
        using hEq
    exact hA_fullColumnRank x hEq'
  have hPredecessorProfileBridge :
      ∀ᶠ t : ℕ in atTop,
        let k := κShift (τ t)
        let j := method.acceptedInnerIndex k - 1
        let β := predecessorStep t
        let g : ℝ → ℝ := fun α : ℝ ↦
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            α
        ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
          DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) ∧
          (∀ α ∈ Set.Ioo (0 : ℝ) 1,
            deriv g α - deriv g 0 ≤ (1 - method.μ) * ν * β) := by
    rcases
        selectedTailPredecessorProfileBridge
          problem
          method
          hObjectiveC1
          hConstraintC1
          pseudoinverseField
          hPseudoInv
          hProblemFullColumnRank
          (κ := fun s : ℕ ↦ κShift (τ s))
          (σbar := σbar)
          (ν := ν)
          (xBar := xBar)
          (dBar := dBar)
          (βTail := predecessorStep)
          (hxTail := hxShift.comp hτ.tendsto_atTop)
          (hdTail := hdShift.comp hτ.tendsto_atTop)
          (hβTail := hPredecessorStepTendsto)
          (hβPos := Filter.Eventually.of_forall hPredecessorStepPos)
          (hν := hν)
          hPredecessorLiveSigma with
      ⟨Kbridge, hKbridge⟩
    exact
      Filter.eventually_atTop.2 ⟨Kbridge, fun t ht ↦ by
        simpa [predecessorStep] using hKbridge ht⟩
  have hPredecessorSufficientDecrease :
      ∀ᶠ t : ℕ in atTop,
        powellYuanSufficientDecrease
          (method.phi
            (κShift (τ t))
            (method.acceptedInnerIndex (κShift (τ t)) - 1))
          (method.phiDerivAtZero
            (κShift (τ t))
            (method.acceptedInnerIndex (κShift (τ t)) - 1))
          method.μ
          (predecessorStep t) := by
    filter_upwards [hPredecessorSigmaSlopeGap, hPredecessorProfileBridge] with t ht hBridge
    rcases ht with ⟨_hSigma, hSlopeLe⟩
    let k := κShift (τ t)
    let j := method.acceptedInnerIndex k - 1
    let β := predecessorStep t
    let g : ℝ → ℝ := fun α : ℝ ↦
      smoothExactPenaltyTrialPath
        problem
        pseudoinverseField
        (method.iterate k)
        (method.searchDirection k)
        β
        σbar
        α
    rcases hPredecessorTransport t with ⟨hAtOne, hAtZero⟩
    have hRegularity :
        ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
          DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := by
      exact ⟨hBridge.1, hBridge.2.1⟩
    have hβPos : 0 < β := by
      simpa [k, j, β, predecessorStep] using hPredecessorStepPos t
    have hDerivAtZero :
        deriv g 0 = β * method.phiDerivAtZero k j := by
      -- Rewrite the origin derivative of the explicit normalized predecessor profile back to
      -- the stored `β * Φ'(0)` data exactly once.
      simpa [k, j, β, g] using (hPredecessorProfileHasDerivAtZero t).deriv
    have hDev' :
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          deriv g α - β * method.phiDerivAtZero k j ≤ (1 - method.μ) * ν * β := by
      intro α hα
      have hDevZero := hBridge.2.2 α hα
      calc
        deriv g α - β * method.phiDerivAtZero k j = deriv g α - deriv g 0 := by
          rw [← hDerivAtZero]
        _ ≤ (1 - method.μ) * ν * β := hDevZero
    have hμ_pos : 0 < method.μ := method.toPowellYuanMethod.mu_mem.1
    have hμ_lt_one : method.μ < 1 := by
      exact lt_trans method.toPowellYuanMethod.mu_mem.2 (by norm_num)
    obtain ⟨ξ, hξ, hSlopeEq⟩ :=
      exists_deriv_eq_slope g (a := (0 : ℝ)) (b := 1) (by norm_num) hRegularity.1 hRegularity.2
    have hDerivLe : deriv g ξ ≤ method.μ * β * method.phiDerivAtZero k j := by
      have hDevξ := hDev' ξ hξ
      have hβ_nonneg : 0 ≤ β := hβPos.le
      have hFactorNonneg : 0 ≤ (1 - method.μ) * β := by
        nlinarith
      have hNegSlope : ν ≤ -method.phiDerivAtZero k j := by
        linarith
      have hBudgetLe :
          (1 - method.μ) * ν * β ≤
            -(1 - method.μ) * β * method.phiDerivAtZero k j := by
        have hMul := mul_le_mul_of_nonneg_left hNegSlope hFactorNonneg
        nlinarith [hMul]
      linarith
    rw [powellYuanSufficientDecrease_iff, hAtZero]
    -- Route correction: the predecessor contradiction is now expressed through the explicit
    -- normalized profile `g`; the mean-value witness reduces the endpoint comparison to one
    -- interior derivative, and the remaining analytic input is precisely `hDev'`.
    calc
      method.phi k j β = g 1 := hAtOne
      _ = g 0 + deriv g ξ := by
            nlinarith [hSlopeEq]
      _ ≤ g 0 + method.μ * β * method.phiDerivAtZero k j := by
            gcongr
      _ =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            β
            σbar
            0 +
            method.μ * β * method.phiDerivAtZero k j := by
            rfl
  have hPredecessorRejected :
      ∀ t : ℕ,
        ¬
          powellYuanSufficientDecrease
            (method.phi
              (κShift (τ t))
              (method.acceptedInnerIndex (κShift (τ t)) - 1))
            (method.phiDerivAtZero
              (κShift (τ t))
              (method.acceptedInnerIndex (κShift (τ t)) - 1))
            method.μ
            (predecessorStep t) := by
    intro t
    let k := κShift (τ t)
    have hk : 1 ≤ k := hκShiftPos (τ t)
    have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk
    have hlt :
        method.acceptedInnerIndex k - 1 < method.acceptedInnerIndex k := by
      simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (Nat.ne_of_gt (hAcceptedPosTau t))
    simpa [predecessorStep, k] using!
      (method.rejectedBeforeAccepted_at hk hNotTerminated hlt).2
  rw [Filter.eventually_atTop] at hPredecessorSufficientDecrease
  rcases hPredecessorSufficientDecrease with ⟨K, hK⟩
  exact hPredecessorRejected K (hK K le_rfl)

private theorem penaltyParameters_eventuallyConstant_of_bounded
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem method k i (method.sigma k i))
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (hSigmaPositive :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → 0 < method.sigma k i)
    (hSigmaZero_eq :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → method.sigma k 0 = method.sigmaStart k)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.sourceIterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d)) :
    ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt method k' := by
  classical
  -- This theorem only uses the source-facing Step-3 sigma interface; boundedness and curvature
  -- are carried here because the public theorem shares one common hypothesis list.
  let _ := problem
  let _ := hConstraintJacobian
  let _ := hSigmaAdmissible
  let _ := hSigmaPositive
  let _ := hx_bounded
  let _ := hd_bounded
  let _ := hB_bounded
  let _ := hA_fullColumnRank
  let _ := hδ
  let _ := hNullspaceCurvature
  by_cases hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j
  · let j0 := Nat.find hTerminated
    have hj0_ge1 : 1 ≤ j0 := (Nat.find_spec hTerminated).1
    have hj0_term : method.terminatedAt j0 := (Nat.find_spec hTerminated).2
    have hNoEarlier : ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j := by
      intro j hj1 hjlt hjterm
      exact (Nat.not_le_of_gt hjlt) (Nat.find_min' hTerminated ⟨hj1, hjterm⟩)
    have hSigmaStart :
        method.sigmaStart j0 = method.initialSigma := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj0_ge1) with ⟨t, ht⟩
      -- The first terminated stage has an entirely active prefix before it.
      have hSigmaStart' :
          method.sigmaStart (t + 1) = method.initialSigma :=
        sigmaStart_eq_initialSigma_of_noTerminationPrefix
          method
          hSigmaInnerLoop_eq_sigmaStart
          t
          (fun j hj1 hjlt ↦ by
            have hjlt' : j < j0 := by simpa [ht] using hjlt
            exact hNoEarlier j hj1 hjlt')
      simpa [ht] using hSigmaStart'
    refine ⟨j0, hj0_ge1, ?_⟩
    refine
      { sigmaZero_pos := ?_
        eventually_eq := ?_ }
    · -- The frozen source-facing value at the first terminated stage is the carried `sigmaStart`.
      rw [sourcePenaltyParameter_eq_sigmaStart_of_firstTermination method hj0_term hNoEarlier]
      rw [hSigmaStart]
      exact method.initialSigma_pos
    · intro k hk i hi
      rcases lt_or_eq_of_le hk with hjk | rfl
      · -- Strictly after the first terminated stage, the source sequence freezes at stage `j0`.
        rw [sourcePenaltyParameter_eq_sigmaStart_of_firstTermination_tail
              method hj0_ge1 hj0_term hNoEarlier hjk]
        rw [sourcePenaltyParameter_eq_sigmaStart_of_firstTermination method hj0_term hNoEarlier]
      · -- At the first terminated stage itself, the only genuine source index is `i = 0`.
        have hi0 : i = 0 := by
          have hNoPast : ¬ ∃ j : ℕ, 1 ≤ j ∧ j < j0 ∧ method.terminatedAt j := by
            intro hPast
            rcases hPast with ⟨j, hj1, hjlt, hjterm⟩
            exact hNoEarlier j hj1 hjlt hjterm
          simpa [IsSourcePenaltyParameterIndex, hNoPast, hj0_term] using hi
        subst hi0
        rfl
  · have hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
      intro j hj
      exact fun hjterm ↦ hTerminated ⟨j, hj, hjterm⟩
    refine ⟨1, le_rfl, ?_⟩
    refine
      { sigmaZero_pos := ?_
        eventually_eq := ?_ }
    · have hNoUpToOne : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1 ∧ method.terminatedAt j := by
        intro hHit
        rcases hHit with ⟨j, hj1, _hjle, hjterm⟩
        exact hNoTermination j hj1 hjterm
      -- On the no-termination branch, the source-facing parameter at stage `1` is the actual
      -- `sigma 1 0`, which equals the initial carried value.
      rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method le_rfl hNoUpToOne]
      rw [hSigmaZero_eq 1 le_rfl (hNoTermination 1 le_rfl), method.sigmaStart_one]
      exact method.initialSigma_pos
    · intro k hk i hi
      have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
        intro hHit
        rcases hHit with ⟨j, hj1, _hjle, hjterm⟩
        exact hNoTermination j hj1 hjterm
      have hNoPast : ¬ ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j := by
        intro hPast
        rcases hPast with ⟨j, hj1, hjlt, hjterm⟩
        exact hNoTermination j hj1 hjterm
      have hkTerm : ¬ method.terminatedAt k := hNoTermination k hk
      have hiEq : i = method.acceptedInnerIndex k := by
        -- Without any earlier or current termination, the genuine source index is exactly the
        -- accepted Step-3 inner-loop index.
        simpa [IsSourcePenaltyParameterIndex, hNoPast, hkTerm] using hi
      have hkSource :
          sourcePenaltyParameter method k i = method.initialSigma := by
        -- Normalize the source-facing accepted penalty to the actual accepted sigma, then to the
        -- carried start value, and finally to the initial sigma along the active run.
        subst hiEq
        rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method hk hNoUpToK]
        rw [hSigmaInnerLoop_eq_sigmaStart k hk hkTerm (method.acceptedInnerIndex k) le_rfl]
        exact
          sigmaStart_eq_initialSigma_of_noTermination
            method
            hSigmaInnerLoop_eq_sigmaStart
            hNoTermination
            hk
      have hOneSource :
          sourcePenaltyParameter method 1 0 = method.initialSigma := by
        have hNoUpToOne : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1 ∧ method.terminatedAt j := by
          intro hHit
          rcases hHit with ⟨j, hj1, _hjle, hjterm⟩
          exact hNoTermination j hj1 hjterm
        rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt method le_rfl hNoUpToOne]
        rw [hSigmaZero_eq 1 le_rfl (hNoTermination 1 le_rfl), method.sigmaStart_one]
      -- Both sides equal the initial carried sigma, so the source-facing parameters agree.
      rw [hkSource, hOneSource]

private theorem searchDirectionNorm_tendsto_zero_of_bounded
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv : isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (hSubproblemObjective :
      ∀ k : ℕ, ∀ d : Point n,
        (method.sqpSubproblem k).objective d.ofLp =
          sqpSubproblemObjective
            (gradient problem.objective (method.iterate k))
            (method.hessianOperator k)
            d)
    (hConstraintValue :
      ∀ k : ℕ, method.constraintValue k = problem.constraintVector (method.iterate k))
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem method k i (method.sigma k i))
    (hSigmaInnerLoop_eq_sigmaStart :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → method.sigma k i = method.sigmaStart k)
    (hSigmaPositive :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → ∀ i : ℕ,
        i ≤ method.acceptedInnerIndex k → 0 < method.sigma k i)
    (hSigmaZero_eq :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → method.sigma k 0 = method.sigmaStart k)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank : ∀ x : Point n, Function.Injective (method.constraintJacobian x))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.sourceIterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    (hPenaltyStabilizes : ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt method k') :
    Tendsto
      (fun k : ℕ ↦ ‖method.sourceSearchDirection k‖)
      atTop
      (nhds (0 : ℝ)) := by
  by_cases hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j
  · -- Once a positive stage terminates, the source-facing search directions are eventually `0`.
    exact sourceSearchDirectionNorm_tendsto_zero_of_firstTermination method hTerminated
  · have hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
      intro j hj
      exact fun hjterm ↦ hTerminated ⟨j, hj, hjterm⟩
    have hActual :
        Tendsto (fun k : ℕ ↦ ‖method.searchDirection k‖) atTop (nhds (0 : ℝ)) :=
      actualSearchDirectionNorm_tendsto_zero_of_noTermination
        problem
        method
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        hPseudoInv
        hSubproblemObjective
        hConstraintValue
        hPhi
        hConstraintJacobian
        hSigmaAdmissible
        hSigmaInnerLoop_eq_sigmaStart
        hx_bounded
        hd_bounded
        hB_bounded
        hA_fullColumnRank
        hδ
        hNullspaceCurvature
        hPenaltyStabilizes
        hNoTermination
    -- Replace the source-facing norms by the actual active-run norms before applying the
    -- dedicated no-termination contradiction helper.
    refine Tendsto.congr' ?_ hActual
    filter_upwards [Filter.Eventually.of_forall fun k ↦
      sourceSearchDirection_eq_searchDirection_of_noTermination method hNoTermination k] with k hk
    simpa [hk]

namespace SmoothExactPenaltyMethod

/-- The accepted/carried Step-3 penalty parameters of a smooth exact penalty method stabilize
from the positive stage `k'` onward at the positive source value recorded at that stage. This
packages the accepted-index corollary of the source conclusion `(12.7.10)` as a reusable owner.
-/
def HasStableAcceptedPenaltyTail
    (method : SmoothExactPenaltyMethod n m) (k' : ℕ) : Prop :=
  0 < sourcePenaltyParameter method k' 0 ∧
    ∀ k : ℕ, k' ≤ k →
      sourcePenaltyParameter method k (method.acceptedInnerIndex k) =
        sourcePenaltyParameter method k' 0

/-- Unfolding `HasStableAcceptedPenaltyTail method k'` gives the source penalty-tail conclusion
on the accepted/carried Step-3 parameters. -/
theorem hasStableAcceptedPenaltyTail_iff
    (method : SmoothExactPenaltyMethod n m) (k' : ℕ) :
    HasStableAcceptedPenaltyTail method k' ↔
      0 < sourcePenaltyParameter method k' 0 ∧
        ∀ k : ℕ, k' ≤ k →
          sourcePenaltyParameter method k (method.acceptedInnerIndex k) =
            sourcePenaltyParameter method k' 0 :=
  Iff.rfl

/-- A compatible witness for the Section 12.7 Step-3 trial model `(12.7.6)` on a fixed smooth
exact penalty run. It packages the chosen pseudoinverse field together with the identification
of the recorded trial model with `smoothExactPenaltyTrialPath`. -/
structure ContinuousTrialModelWitness
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m) where
  pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ
  isPseudoInv :
    isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField
  phi_eq_trialPath :
    ∀ k i : ℕ, ∀ α : ℝ,
      method.phi k i (α * method.beta k i) =
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          (method.beta k i)
          (method.sigma k i)
          α

private theorem penaltyAndDirectionDecay_of_bounded_strengthened
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hContinuousTrialModel :
      ContinuousTrialModelWitness problem method.toSmoothExactPenaltyMethod)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d)) :
    ∃ k' : ℕ, 1 ≤ k' ∧
      PenaltyParameterStabilizesAt method.toSmoothExactPenaltyMethod k' ∧
      Tendsto
        (fun k : ℕ ↦ ‖method.sourceSearchDirection k‖)
        atTop
        (nhds (0 : ℝ)) := by
  rcases hContinuousTrialModel with
    ⟨pseudoinverseField, hPseudoInv, hPhi⟩
  rcases method.isFor with
    ⟨_, _, hSubproblemObjective, hConstraintValue, _, hSigmaBridge, hConstraintJacobian⟩
  let base : SmoothExactPenaltyMethod n m := method.toSmoothExactPenaltyMethod
  have hConstraintJacobianEq :
      ∀ x : Point n, base.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    ext lam i
    -- Upgrade the pointwise bridge stored in `method.isFor` to an equality of linear maps.
    exact congrArg (fun v : Point n ↦ v i) (hConstraintJacobian x lam)
  have hSigmaAdmissible :
      ∀ k : ℕ, 1 ≤ k → ¬ base.terminatedAt k → ∀ i : ℕ,
        i ≤ base.acceptedInnerIndex k →
          satisfiesSmoothExactPenaltySlopeCondition problem base k i (base.sigma k i) := by
    intro k hk hNotTerminated i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · -- Every predecessor trial is still sigma-admissible on a nonterminated stage.
      exact
        (hSigmaBridge k i (method.sigma k i)).1
          (method.rejectedBeforeAccepted_at hk hNotTerminated hlt).1
    · -- The accepted inner-loop index is sigma-admissible by construction.
      exact
        (hSigmaBridge k (method.acceptedInnerIndex k)
          (method.sigma k (method.acceptedInnerIndex k))).1
          (method.acceptedSigmaCondition_at hk hNotTerminated)
  have hJacobianFullColumnRank :
      ∀ x : Point n, Function.Injective (base.constraintJacobian x) := by
    intro x y₁ y₂ hEq
    have hEq' :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) y₁ =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) y₂ := by
      simpa [constraintJacobian_eq_constraintGradientMatrix problem base hConstraintJacobianEq x]
        using hEq
    exact hA_fullColumnRank x hEq'
  have hPenaltyStabilizes :
      ∃ k' : ℕ, 1 ≤ k' ∧ PenaltyParameterStabilizesAt base k' :=
    penaltyParameters_eventuallyConstant_of_bounded
      problem
      base
      hConstraintJacobianEq
      hSigmaAdmissible
      method.sigma_eq_sigmaStart_of_live
      method.sigma_pos_of_live
      method.sigma_zero_eq_sigmaStart
      hx_bounded
      hd_bounded
      hB_bounded
      hJacobianFullColumnRank
      hδ
      (fun k hk d hd ↦ by
        -- Rewrite the source nullspace curvature hypothesis from the problem Jacobian to the
        -- method-owned Jacobian expected by the private boundedness theorem.
        let A :=
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (base.sourceIterate k))
        have hAdjointContinuous :
            A.adjoint.toContinuousLinearMap = A.toContinuousLinearMap.adjoint :=
          LinearMap.adjoint_toContinuousLinearMap A
        have hdCont : A.toContinuousLinearMap.adjoint d = 0 := by
          simpa [A, constraintJacobian_eq_constraintGradientMatrix
            problem
            base
            hConstraintJacobianEq
            (base.sourceIterate k)] using hd
        have hdLinear : A.adjoint d = 0 := by
          have hApply :
              A.adjoint d = A.toContinuousLinearMap.adjoint d :=
            congrArg (fun f : Point n →L[ℝ] LagrangeNewtonMultiplier m ↦ f d)
              hAdjointContinuous
          rw [hApply]
          exact hdCont
        simpa [A] using hNullspaceCurvature k hk d hdLinear)
  have hDirectionDecay :
      Tendsto (fun k : ℕ ↦ ‖base.sourceSearchDirection k‖) atTop (nhds (0 : ℝ)) :=
    searchDirectionNorm_tendsto_zero_of_bounded
      problem
      base
      hObjectiveC1
      hConstraintC1
      pseudoinverseField
      hPseudoInv
      hSubproblemObjective
      hConstraintValue
      hPhi
      hConstraintJacobianEq
      hSigmaAdmissible
      method.sigma_eq_sigmaStart_of_live
      method.sigma_pos_of_live
      method.sigma_zero_eq_sigmaStart
      hx_bounded
      hd_bounded
      hB_bounded
      hJacobianFullColumnRank
      hδ
      (fun k hk d hd ↦ by
        -- The source theorem is stated with the problem Jacobian, so rewrite to the method API.
        let A :=
          Matrix.toEuclideanLin (problem.constraintGradientMatrix (base.sourceIterate k))
        have hAdjointContinuous :
            A.adjoint.toContinuousLinearMap = A.toContinuousLinearMap.adjoint :=
          LinearMap.adjoint_toContinuousLinearMap A
        have hdCont : A.toContinuousLinearMap.adjoint d = 0 := by
          simpa [A, constraintJacobian_eq_constraintGradientMatrix
            problem
            base
            hConstraintJacobianEq
            (base.sourceIterate k)] using hd
        have hdLinear : A.adjoint d = 0 := by
          have hApply :
              A.adjoint d = A.toContinuousLinearMap.adjoint d :=
            congrArg (fun f : Point n →L[ℝ] LagrangeNewtonMultiplier m ↦ f d)
              hAdjointContinuous
          rw [hApply]
          exact hdCont
        simpa [A] using hNullspaceCurvature k hk d hdLinear)
      hPenaltyStabilizes
  rcases hPenaltyStabilizes with ⟨k', hk', hPenaltyTail⟩
  -- The public theorem is the direct product of penalty stabilization and direction decay.
  exact ⟨k', hk', hPenaltyTail, hDirectionDecay⟩

/-- Lemma 12 7 2: if the source sequences `{x_k}`, `{d_k}`, and `{B_k}` recorded by the
Section 12.7 smooth exact penalty run `method : SmoothExactPenaltyMethodRunFor problem`
generated by Algorithm 12.7.1 for the fixed equality-constrained problem
`problem : EqualityConstrainedProblem n m` are bounded,
if `problem.objective` and every component of `problem.constraint` are continuously
differentiable, if `A(x) = ∇ c(x)ᵀ`,
represented by
`problem.constraintGradientMatrix x`, has full column rank for every `x`, and if the uniform
nullspace curvature condition `(12.7.9)` holds along the source iterates, then there exists a
positive stage `k'` such that the source Step-3 penalty parameters satisfy the stabilization
conclusion `(12.7.10)`, encoded by
`PenaltyParameterStabilizesAt method.toSmoothExactPenaltyMethod k'`, and the source
search-direction sequence satisfies `(12.7.11)`, namely `‖d_k‖ ⟶ 0` as `k → ∞`. -/
theorem penaltyAndDirectionDecay_of_bounded
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d)) :
    ∃ k' : ℕ, 1 ≤ k' ∧
      PenaltyParameterStabilizesAt method.toSmoothExactPenaltyMethod k' ∧
      Tendsto
        (fun k : ℕ ↦ ‖method.sourceSearchDirection k‖)
        atTop
        (nhds (0 : ℝ)) := by
  rcases method.isFor with
    ⟨pseudoinverseField, hPseudoInv, _hSubproblemObjective, _hConstraintValue, hPhi, _hSigmaBridge,
      _hConstraintJacobian⟩
  let hContinuousTrialModel :
      ContinuousTrialModelWitness problem method.toSmoothExactPenaltyMethod :=
    ⟨pseudoinverseField, hPseudoInv, hPhi⟩
  -- The public source-facing theorem is a direct wrapper around the strengthened owner theorem.
  exact
    penaltyAndDirectionDecay_of_bounded_strengthened
      problem
      method
      hObjectiveC1
      hConstraintC1
      hContinuousTrialModel
      hx_bounded
      hd_bounded
      hB_bounded
      hA_fullColumnRank
      hδ
      hNullspaceCurvature

end SmoothExactPenaltyMethod

end Chapter12Lemma1272
