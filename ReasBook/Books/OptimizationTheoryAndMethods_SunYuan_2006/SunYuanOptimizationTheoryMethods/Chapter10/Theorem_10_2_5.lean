/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_2_5.MinimalViolation
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_2_5.Nontermination
import SunYuanOptimizationTheoryMethods.Chapter10.Lemma_10_2_2

noncomputable section

open Filter
open StandardPenaltyProblem

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace SimplePenaltyFunctionMethod

/-- The source comparison consequence `(10.2.25)` for a nonterminating simple penalty run,
encoded directly in filter form: for every comparison point `xHat` and every positive error
`δ`, the powered violation values `‖c⁽-⁾(x(σ_k))‖^α` are eventually bounded above by
`‖c⁽-⁾(xHat)‖^α + δ`. This is the exact asymptotic estimate used in the textbook proof of
Theorem 10.2.5 to derive `(10.2.22)` from the stagewise comparison `(10.2.20)`. -/
def poweredViolationEventuallyLE (method : SimplePenaltyFunctionMethod n m) : Prop :=
  ∀ xHat : Point, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ k : ℕ in atTop,
      Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ method.penaltyExponent ≤
        Real.rpow ‖c⁽-⁾[method.problem] xHat‖ method.penaltyExponent + δ

/-- Unfolding `method.poweredViolationEventuallyLE` gives the direct filter encoding of the
source estimate `(10.2.25)` used in the proof of Theorem 10.2.5. -/
theorem poweredViolationEventuallyLE_iff
    (method : SimplePenaltyFunctionMethod n m) :
    method.poweredViolationEventuallyLE ↔
      ∀ xHat : Point, ∀ δ : ℝ, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖
              method.penaltyExponent ≤
            Real.rpow ‖c⁽-⁾[method.problem] xHat‖ method.penaltyExponent + δ :=
  Iff.rfl

/-- Auxiliary ambient regularity package for Chapter10 Theorem 10.2.5: the source proof passes
subsequence limits through the Chapter 10 violation map `c⁽-⁾` and the objective
`method.problem.objective`. Since these continuity assumptions are not yet stored on
`StandardPenaltyProblem`, they remain a separate same-file helper owner for later proof work and
for the theorem-level run packaging below. -/
structure AccumulationPointHypotheses
    (method : SimplePenaltyFunctionMethod n m) : Prop where
  constraintViolationContinuous : Continuous (c⁽-⁾[method.problem])
  objectiveContinuous : Continuous method.problem.objective

/-- Smart constructor for the ambient Section 10.2 regularity package used in
Chapter10 Theorem 10.2.5 (3). -/
def accumulationPointHypothesesOfContinuous
    (method : SimplePenaltyFunctionMethod n m)
    (hConstraintViolationContinuous : Continuous (c⁽-⁾[method.problem]))
    (hObjectiveContinuous : Continuous method.problem.objective) :
    method.AccumulationPointHypotheses where
  constraintViolationContinuous := hConstraintViolationContinuous
  objectiveContinuous := hObjectiveContinuous

/-- The ambient Section 10.2 regularity package yields continuity of the Chapter 10 violation map
at every point, including any accumulation point used in Theorem 10.2.5 (3). -/
theorem AccumulationPointHypotheses.constraintViolationContinuousAt
    {method : SimplePenaltyFunctionMethod n m}
    (hSource : method.AccumulationPointHypotheses) (x : Point) :
    ContinuousAt (c⁽-⁾[method.problem]) x :=
  hSource.constraintViolationContinuous.continuousAt

/-- The ambient Section 10.2 regularity package yields continuity of the objective at every point,
including any accumulation point used in Theorem 10.2.5 (3). -/
theorem AccumulationPointHypotheses.objectiveContinuousAt
    {method : SimplePenaltyFunctionMethod n m}
    (hSource : method.AccumulationPointHypotheses) (x : Point) :
    ContinuousAt method.problem.objective x :=
  hSource.objectiveContinuous.continuousAt

/-- Helper for Chapter10 Theorem 10.2.5: in the nonterminating regime, each reached step updates
the penalty parameter by the textbook factor `10`. -/
theorem penaltyParameter_succ_eq_ten_mul_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k := by
  -- Nontermination gives both reachability of stage `k` and failure of its stopping test.
  have hreached : method.reached k :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate k hk
  exact method.penaltyParameter_update_eq hk hreached
    (method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk)

/-- Helper for Chapter10 Theorem 10.2.5: in the nonterminating regime, the stage parameters obey
the geometric closed form `σ_k = 10^(k - 1) * σ₁` for every `k ≥ 1`. -/
theorem penaltyParameter_eq_pow_mul_initial_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.penaltyParameter k =
      (10 : ℝ) ^ (k - 1) * method.initialPenaltyParameter := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  induction t with
  | zero =>
      -- The first stage uses the recorded initial penalty parameter.
      simp [method.penaltyParameter_one]
  | succ t iht =>
      have hstage : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
      -- Each later stage multiplies the previous penalty parameter by `10`.
      calc
        method.penaltyParameter (1 + (t + 1))
            = method.penaltyParameter ((t + 1) + 1) := by
              simp [Nat.add_comm]
        _ = 10 * method.penaltyParameter (t + 1) :=
          method.penaltyParameter_succ_eq_ten_mul_of_doesNotTerminateFinitely
            hNoTerminate hstage
        _ = 10 * ((10 : ℝ) ^ ((t + 1) - 1) * method.initialPenaltyParameter) := by
          have iht' :
              method.penaltyParameter (t + 1) =
                (10 : ℝ) ^ ((t + 1) - 1) * method.initialPenaltyParameter := by
            have hprev :=
              iht (show 1 ≤ 1 + t by simp)
            rw [Nat.add_comm] at hprev
            exact hprev
          rw [iht']
        _ = (10 : ℝ) ^ (t + 1) * method.initialPenaltyParameter := by
          simp [pow_succ, mul_left_comm, mul_comm]
        _ = (10 : ℝ) ^ ((1 + (t + 1)) - 1) * method.initialPenaltyParameter := by
          simp

/-- Helper for Chapter10 Theorem 10.2.5: consecutive stagewise subproblem minimizers have
nondecreasing objective values along a nonterminating run. -/
theorem subproblemSolution_objective_mono_succ_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k : ℕ} (hk : 1 ≤ k) :
    method.problem.objective (method.subproblemSolution k) ≤
      method.problem.objective (method.subproblemSolution (k + 1)) := by
  -- Normalize the two stage-minimizer inequalities to the common `f + σ * v` form.
  have hkReached : method.reached k :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate k hk
  have hkSuccReached : method.reached (k + 1) :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
  have hkActive : ¬ method.terminatedAt k :=
    method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk
  have hPenaltyUpdate :
      method.penaltyParameter (k + 1) = 10 * method.penaltyParameter k :=
    method.penaltyParameter_update_eq hk hkReached hkActive
  set fk : ℝ := method.problem.objective (method.subproblemSolution k)
  set fkSucc : ℝ := method.problem.objective (method.subproblemSolution (k + 1))
  set vk : ℝ :=
    Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ method.penaltyExponent
  set vkSucc : ℝ :=
    Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution (k + 1))‖
      method.penaltyExponent
  have hMinAtK :
      fk + method.penaltyParameter k * vk ≤
        fkSucc + method.penaltyParameter k * vkSucc := by
    simpa [fk, fkSucc, vk, vkSucc, StandardPenaltyProblem.simplePenaltyObjective_apply] using!
      (isMinOn_univ_iff.mp (method.subproblemSolution_isMinimizer hk hkReached))
        (method.subproblemSolution (k + 1))
  have hMinAtSucc :
      fkSucc + method.penaltyParameter (k + 1) * vkSucc ≤
        fk + method.penaltyParameter (k + 1) * vk := by
    simpa [fk, fkSucc, vk, vkSucc, StandardPenaltyProblem.simplePenaltyObjective_apply] using!
      (isMinOn_univ_iff.mp
        (method.subproblemSolution_isMinimizer
          (Nat.succ_le_succ (Nat.zero_le k)) hkSuccReached))
        (method.subproblemSolution k)
  have hkPenaltyPos : 0 < method.penaltyParameter k :=
    method.penaltyParameterPos k hk hkReached
  -- Eliminating the penalty terms recovers monotonicity of the objective values.
  rw [hPenaltyUpdate] at hMinAtSucc
  nlinarith

/-- Helper for Chapter10 Theorem 10.2.5: stagewise objective values are monotone nondecreasing
along a nonterminating run. -/
theorem subproblemSolution_objective_mono_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    method.problem.objective (method.subproblemSolution k) ≤
      method.problem.objective (method.subproblemSolution l) := by
  induction hkl with
  | refl =>
      simp
  | @step l hkl ih =>
      have hl : 1 ≤ l := le_trans hk hkl
      exact le_trans ih
        (method.subproblemSolution_objective_mono_succ_of_doesNotTerminateFinitely
          hNoTerminate hl)

/-- Helper for Chapter10 Theorem 10.2.5: the powered violation terms satisfy the source
comparison estimate `(10.2.25)` along every nonterminating run. -/
theorem poweredViolationEventuallyLE_of_doesNotTerminateFinitely
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    method.poweredViolationEventuallyLE := by
  rw [method.poweredViolationEventuallyLE_iff]
  intro xHat δ hδ
  -- The geometric penalty growth lets us dominate the objective gap by `δ * σ_k`.
  have hPowTendsto :
      Tendsto (fun t : ℕ ↦ (10 : ℝ) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)
  have hGeometricTendsto :
      Tendsto
        (fun t : ℕ ↦ (10 : ℝ) ^ t * method.initialPenaltyParameter)
        atTop
        atTop :=
    hPowTendsto.atTop_mul_const' method.initialPenaltyParameterPos
  have hScaledTendsto :
      Tendsto
        (fun t : ℕ ↦ δ * ((10 : ℝ) ^ t * method.initialPenaltyParameter))
        atTop
        atTop :=
    Filter.Tendsto.const_mul_atTop hδ hGeometricTendsto
  set f1 : ℝ := method.problem.objective (method.subproblemSolution 1)
  have hEventuallyLarge :
      ∀ᶠ t : ℕ in atTop,
        method.problem.objective xHat - f1 ≤
          δ * ((10 : ℝ) ^ t * method.initialPenaltyParameter) :=
    hScaledTendsto.eventually_ge_atTop (method.problem.objective xHat - f1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallyLarge
  refine Filter.eventually_atTop.2 ?_
  refine ⟨max 1 (N + 1), ?_⟩
  intro k hkLarge
  have hk : 1 ≤ k := le_trans (le_max_left _ _) hkLarge
  have hkReached : method.reached k :=
    method.reached_of_doesNotTerminateFinitely hNoTerminate k hk
  have hObjectiveLower :
      f1 ≤ method.problem.objective (method.subproblemSolution k) := by
    simpa [f1] using
      (method.subproblemSolution_objective_mono_of_doesNotTerminateFinitely
        hNoTerminate (show 1 ≤ (1 : ℕ) by simp) hk)
  set vk : ℝ :=
    Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ method.penaltyExponent
  set vHat : ℝ :=
    Real.rpow ‖c⁽-⁾[method.problem] xHat‖ method.penaltyExponent
  have hStageMin :
      method.problem.objective (method.subproblemSolution k) +
          method.penaltyParameter k * vk ≤
        method.problem.objective xHat + method.penaltyParameter k * vHat := by
    simpa [vk, vHat, StandardPenaltyProblem.simplePenaltyObjective_apply] using!
      (isMinOn_univ_iff.mp (method.subproblemSolution_isMinimizer hk hkReached)) xHat
  have hGapBound :
      method.problem.objective xHat - f1 ≤ δ * method.penaltyParameter k := by
    have hNk : N ≤ k - 1 := by
      omega
    have hNk' := hN (k - 1) hNk
    calc
      method.problem.objective xHat - f1 ≤
          δ * ((10 : ℝ) ^ (k - 1) * method.initialPenaltyParameter) := hNk'
      _ = δ * method.penaltyParameter k := by
        rw [method.penaltyParameter_eq_pow_mul_initial_of_doesNotTerminateFinitely
          hNoTerminate hk]
  have hkPenaltyPos : 0 < method.penaltyParameter k :=
    method.penaltyParameterPos k hk hkReached
  -- The stagewise minimizer inequality and the lower bound on `f(x(σ_k))` force the powered
  -- violation gap to be at most `δ`.
  have hFinal :
      vk ≤ vHat + δ := by
    nlinarith
  simpa [vk, vHat] using hFinal

/-- Helper for Chapter10 Theorem 10.2.5: each reached stagewise minimizer also minimizes the
objective on the attained violation sublevel set from Lemma 10.2.2. -/
theorem subproblemSolution_isMinOnObjectiveOnViolationSublevelSet
    (method : SimplePenaltyFunctionMethod n m)
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    IsMinOn
      method.problem.objective
      (simplePenaltyViolationSublevelSet
        method.problem.constraintViolation
        ‖method.problem.constraintViolation (method.subproblemSolution k)‖)
      (method.subproblemSolution k) := by
  exact
    isMinOnObjectiveOnSimplePenaltyViolationSublevelSet_of_isMinOn_simplePenaltyObjective
      method.problem
      (method.penaltyParameterPos k hk hreached).le
      method.penaltyExponentPos.le
      (method.subproblemSolution k)
      (method.subproblemSolution_isMinimizer hk hreached)

/-- Helper for Chapter10 Theorem 10.2.5: every point of the minimal-violation set belongs to the
attained violation sublevel set of each reached stage, so Lemma 10.2.2 bounds the objective of
the stagewise minimizer by the objective at that point. -/
theorem subproblemSolution_objective_le_of_mem_minimalViolationSet
    (method : SimplePenaltyFunctionMethod n m)
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) {y : Point}
    (hy : y ∈ method.problem.minimalViolationSet) :
    method.problem.objective (method.subproblemSolution k) ≤ method.problem.objective y := by
  -- First reinterpret the stagewise simple-penalty minimizer through Lemma 10.2.2.
  have hStageMin :
      IsMinOn
        method.problem.objective
        (simplePenaltyViolationSublevelSet
          method.problem.constraintViolation
          ‖method.problem.constraintViolation (method.subproblemSolution k)‖)
        (method.subproblemSolution k) :=
    method.subproblemSolution_isMinOnObjectiveOnViolationSublevelSet hk hreached
  have hyEq :
      ‖c⁽-⁾[method.problem] y‖ = method.problem.minimalViolationValue :=
    (StandardPenaltyProblem.mem_minimalViolationSet_iff method.problem y).1 hy
  have hyMem :
      y ∈ simplePenaltyViolationSublevelSet
        method.problem.constraintViolation
        ‖method.problem.constraintViolation (method.subproblemSolution k)‖ := by
    -- Minimal-violation points lie below every attained stagewise violation radius.
    rw [mem_simplePenaltyViolationSublevelSet_iff, hyEq]
    exact method.problem.minimalViolationValue_le_constraintViolationNorm
      (method.subproblemSolution k)
  exact (isMinOn_iff.mp hStageMin) y hyMem

/-- Chapter10 Theorem 10.2.5 (1): if Algorithm 10.2.3 does not terminate finitely, then the
minimal violation value of `x ↦ ‖c⁽-⁾[method.problem] x‖` is at least the tolerance `ε`. -/
theorem minimalViolationValue_ge_tolerance
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    method.tolerance ≤ method.problem.minimalViolationValue := by
  -- Argue by contradiction: a strictly smaller minimal violation value would force eventual
  -- termination through the source comparison estimate.
  by_contra hTol
  have hMinimalLt : method.problem.minimalViolationValue < method.tolerance :=
    lt_of_not_ge hTol
  unfold StandardPenaltyProblem.minimalViolationValue at hMinimalLt
  obtain ⟨r, ⟨xHat, rfl⟩, hxHatLt⟩ :=
    exists_lt_of_csInf_lt
      (Set.range_nonempty (fun x : Point ↦ ‖c⁽-⁾[method.problem] x‖))
      hMinimalLt
  let tolPow : ℝ := Real.rpow method.tolerance method.penaltyExponent
  let xPow : ℝ := Real.rpow ‖c⁽-⁾[method.problem] xHat‖ method.penaltyExponent
  have hPowLt :
      xPow < tolPow := by
    exact Real.rpow_lt_rpow (norm_nonneg _) hxHatLt method.penaltyExponentPos
  let δ : ℝ :=
    (tolPow - xPow) / 2
  have hδ : 0 < δ := by
    have hDiffPos : 0 < tolPow - xPow := sub_pos.mpr hPowLt
    dsimp [δ]
    exact div_pos hDiffPos (by positivity)
  have hEventually :=
    method.poweredViolationEventuallyLE_of_doesNotTerminateFinitely hNoTerminate xHat δ hδ
  have hEventuallyTerminate : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ method.terminatedAt k := by
    filter_upwards [eventually_ge_atTop 1, hEventually] with k hk hkBound
    have hUpper : xPow + δ < tolPow := by
      dsimp [δ]
      nlinarith [hPowLt]
    have hkPowLt :
        Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ method.penaltyExponent <
          tolPow := by
      exact lt_of_le_of_lt hkBound hUpper
    have hkNormLt :
        ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ < method.tolerance :=
      (Real.rpow_lt_rpow_iff
        (norm_nonneg _)
        method.toleranceNonneg
        method.penaltyExponentPos).1 hkPowLt
    exact ⟨hk, hkNormLt.le⟩
  obtain ⟨k, hk, hkTerm⟩ := hEventuallyTerminate.exists
  exact (method.not_terminatedAt_of_doesNotTerminateFinitely hNoTerminate hk) hkTerm

/-- Chapter10 Theorem 10.2.5 (2): if Algorithm 10.2.3 does not terminate finitely, then the
violation norms of the stage solutions `x(σ_k)` converge to the minimal violation value. -/
theorem violationNorm_tendsto_minimalViolationValue
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto
      (fun k : ℕ ↦ ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖)
      atTop
      (nhds method.problem.minimalViolationValue) := by
  -- Use the canonical lower bound for every stage and the source comparison estimate for the
  -- upper neighborhoods of the infimum.
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with k
    exact lt_of_lt_of_le ha
      (method.problem.minimalViolationValue_le_constraintViolationNorm
        (method.subproblemSolution k))
  · intro a ha
    have haNonneg : 0 ≤ a :=
      le_trans method.problem.minimalViolationValue_nonneg ha.le
    have hInf : method.problem.minimalViolationValue < a := ha
    unfold StandardPenaltyProblem.minimalViolationValue at hInf
    obtain ⟨r, ⟨xHat, rfl⟩, hxHatLt⟩ :=
      exists_lt_of_csInf_lt
        (Set.range_nonempty (fun x : Point ↦ ‖c⁽-⁾[method.problem] x‖))
        hInf
    let aPow : ℝ := Real.rpow a method.penaltyExponent
    let xPow : ℝ := Real.rpow ‖c⁽-⁾[method.problem] xHat‖ method.penaltyExponent
    have hPowLt :
        xPow < aPow := by
      exact Real.rpow_lt_rpow (norm_nonneg _) hxHatLt method.penaltyExponentPos
    let δ : ℝ :=
      (aPow - xPow) / 2
    have hδ : 0 < δ := by
      have hDiffPos : 0 < aPow - xPow := sub_pos.mpr hPowLt
      dsimp [δ]
      exact div_pos hDiffPos (by positivity)
    have hEventually :=
      method.poweredViolationEventuallyLE_of_doesNotTerminateFinitely hNoTerminate xHat δ hδ
    filter_upwards [hEventually] with k hkBound
    have hUpper : xPow + δ < aPow := by
      dsimp [δ]
      nlinarith [hPowLt]
    have hkPowLt :
        Real.rpow ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ method.penaltyExponent <
          aPow := by
      exact lt_of_le_of_lt hkBound hUpper
    exact
      (Real.rpow_lt_rpow_iff (norm_nonneg _) haNonneg method.penaltyExponentPos).1 hkPowLt

/-- Helper for Chapter10 Theorem 10.2.5 (3): with the auxiliary continuity package used in the
source proof to pass subsequence limits through `c⁽-⁾[method.problem]` and
`method.problem.objective`, any accumulation point `xStar` of the stage-solution sequence
`x(σ_k)` solves the minimal-violation constrained problem. -/
theorem accumulationPoint_isMinOn_minimalViolationSet_of_hypotheses
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    (hSource : method.AccumulationPointHypotheses)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (method.subproblemSolution ∘ φ) atTop (nhds xStar)) :
    xStar ∈ method.problem.minimalViolationSet ∧
      IsMinOn method.problem.objective method.problem.minimalViolationSet xStar := by
  -- Shift the subsequence once so every stage index is positive and usable with the run API.
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψPos : ∀ k : ℕ, 1 ≤ ψ k := by
    intro k
    dsimp [ψ]
    have hlt : φ 0 < φ (k + 1) := hφ (Nat.succ_pos k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hxStarShift :
      Tendsto (method.subproblemSolution ∘ ψ) atTop (nhds xStar) := by
    -- This keeps the same accumulation point while avoiding the unusable index `0`.
    convert hxStar.comp (Filter.tendsto_add_atTop_nat 1) using 1
    funext k
    rfl
  have hψTendsto : Tendsto ψ atTop atTop := by
    -- The shifted subsequence is still strictly increasing and hence tends to `atTop`.
    exact hφ.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hViolationSubseq :
      Tendsto
        (fun k : ℕ ↦ ‖c⁽-⁾[method.problem] (method.subproblemSolution (ψ k))‖)
        atTop
        (nhds method.problem.minimalViolationValue) :=
    (method.violationNorm_tendsto_minimalViolationValue hNoTerminate).comp hψTendsto
  have hViolationAtStar :
      Tendsto
        (fun k : ℕ ↦ ‖c⁽-⁾[method.problem] (method.subproblemSolution (ψ k))‖)
        atTop
        (nhds ‖c⁽-⁾[method.problem] xStar‖) := by
    exact (hSource.constraintViolationContinuousAt xStar).norm.tendsto.comp hxStarShift
  have hxStarEq :
      ‖c⁽-⁾[method.problem] xStar‖ = method.problem.minimalViolationValue :=
    tendsto_nhds_unique hViolationAtStar hViolationSubseq
  have hxStarMem : xStar ∈ method.problem.minimalViolationSet := by
    exact (StandardPenaltyProblem.mem_minimalViolationSet_iff method.problem xStar).2 hxStarEq
  refine ⟨hxStarMem, ?_⟩
  rw [isMinOn_iff]
  intro y hy
  have hObjectiveSubseq :
      Tendsto
        (fun k : ℕ ↦ method.problem.objective (method.subproblemSolution (ψ k)))
        atTop
        (nhds (method.problem.objective xStar)) :=
    (hSource.objectiveContinuousAt xStar).tendsto.comp hxStarShift
  have hStageLe :
      ∀ k : ℕ,
        method.problem.objective (method.subproblemSolution (ψ k)) ≤
          method.problem.objective y := by
    intro k
    exact method.subproblemSolution_objective_le_of_mem_minimalViolationSet
      (hψPos k)
      (method.reached_of_doesNotTerminateFinitely hNoTerminate (ψ k) (hψPos k))
      hy
  have hClosed :
      IsClosed (Set.Iic (method.problem.objective y)) :=
    isClosed_Iic
  have hMemClosed :
      method.problem.objective xStar ∈ Set.Iic (method.problem.objective y) :=
    hClosed.mem_of_tendsto hObjectiveSubseq
      (Eventually.of_forall fun k ↦ hStageLe k)
  exact hMemClosed

/-- Chapter10 Theorem 10.2.5 (3): if Algorithm 10.2.3 does not terminate finitely, then under
the auxiliary continuity package used in the source proof, any accumulation point `xStar` of the
stage-solution sequence `x(σ_k)` solves the minimal-violation constrained problem
`(10.2.23)`-`(10.2.24)`. -/
theorem accumulationPoint_isMinOn_minimalViolationSet
    (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    (hSource : method.AccumulationPointHypotheses)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (method.subproblemSolution ∘ φ) atTop (nhds xStar)) :
    xStar ∈ method.problem.minimalViolationSet ∧
      IsMinOn method.problem.objective method.problem.minimalViolationSet xStar :=
  method.accumulationPoint_isMinOn_minimalViolationSet_of_hypotheses
    hNoTerminate hSource hφ hxStar

end SimplePenaltyFunctionMethod

#print axioms StandardPenaltyProblem.minimalViolationValue
#print axioms StandardPenaltyProblem.minimalViolationSet

end
