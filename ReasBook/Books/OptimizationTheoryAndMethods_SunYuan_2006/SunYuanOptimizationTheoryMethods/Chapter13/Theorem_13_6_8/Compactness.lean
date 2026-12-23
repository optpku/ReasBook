/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.Basic

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- Helper for Chapter13 Theorem 13.6.8: the bounded closed set `ω` from Assumption 13.6.2 is
compact in the finite-dimensional Euclidean stage space. -/
private theorem isCompact_omega_of_satisfiesAssumption1362
    {method : @PowellYuanTrustRegionMethod m n}
    (h1362 : method.satisfiesAssumption1362) :
    IsCompact h1362.omega := by
  -- Heine-Borel turns the recorded closed bounded source set `ω` into a compact set.
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact ⟨h1362.omega_closed, h1362.omega_bounded⟩

/-- Helper for Chapter13 Theorem 13.6.8: Assumption 13.6.2 yields a convergent subsequence of
the shifted iterates `x_(k+1)` inside the compact source set `ω`. -/
private theorem NoStep2Run.existsConvergentShiftedIterateSubsequence_of_satisfiesAssumption1362
    (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ h1362.omega ∧
        ∃ φ : ℕ → ℕ,
          StrictMono φ ∧
            Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) := by
  have hCompact : IsCompact h1362.omega :=
    isCompact_omega_of_satisfiesAssumption1362 h1362
  have hIteratesInOmega :
      ∀ k : ℕ, method.iterate (k + 1) ∈ h1362.omega := by
    -- Every shifted iterate is one of the source iterates constrained to lie in `ω`.
    intro k
    exact h1362.iterate_mem_omega (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rcases hCompact.tendsto_subseq hIteratesInOmega with ⟨xStar, hxStar, φ, hφ, hTendsto⟩
  -- Repackage the compactness subsequence on the shifted iterate surface used in this theorem.
  refine ⟨xStar, hxStar, φ, hφ, ?_⟩
  -- Normalize the composed shifted-iterate subsequence to the explicit `φ k + 1` spelling.
  convert hTendsto using 1
  funext k
  rfl

/-- Helper for Chapter13 Theorem 13.6.8: a nonnegative real sequence with `Filter.liminf = 0`
and the explicit real-valued coboundedness witness admits a strictly increasing subsequence
converging to `0`. -/
private theorem existsStrictMonoSubsequence_tendsto_zero_of_liminf_eq_zero
    (u : ℕ → ℝ)
    (hu_nonneg : ∀ k : ℕ, 0 ≤ u k)
    (hu_cobounded : Filter.atTop.IsCoboundedUnder (· ≥ ·) u)
    (hliminf : Filter.liminf u Filter.atTop = 0) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto (fun k : ℕ ↦ u (φ k)) atTop (nhds 0) := by
  have hFrequentSmall : ∀ j : ℕ, ∃ᶠ k : ℕ in atTop, u k < 1 / (j + 1 : ℝ) := by
    intro j
    have hTarget : Filter.liminf u Filter.atTop < 1 / (j + 1 : ℝ) := by
      -- Compare the liminf value `0` against the explicit shrinking benchmark `1 / (j + 1)`.
      have hpos : 0 < (1 / (j + 1 : ℝ)) := by
        positivity
      simpa [hliminf] using hpos
    exact Filter.frequently_lt_of_liminf_lt hu_cobounded hTarget
  have hChoose :
      ∀ j N : ℕ, ∃ k : ℕ, N ≤ k ∧ u k < 1 / (j + 1 : ℝ) := by
    intro j N
    -- Turn each frequent small-value tail into a concrete index beyond the requested cutoff `N`.
    exact Filter.Frequently.forall_exists_of_atTop (hFrequentSmall j) N
  classical
  let φ : ℕ → ℕ :=
    Nat.rec
      (Classical.choose (hChoose 0 0))
      (fun j prev ↦ Classical.choose (hChoose (j + 1) (prev + 1)))
  have hφ_small : ∀ j : ℕ, u (φ j) < 1 / (j + 1 : ℝ) := by
    intro j
    cases j with
    | zero =>
        -- The initial subsequence value is chosen to satisfy the first benchmark directly.
        simpa [φ] using (Classical.choose_spec (hChoose 0 0)).2
    | succ j =>
        -- Each recursive step is chosen past the previous index and below the next benchmark.
        simpa [φ] using
          (Classical.choose_spec (hChoose (j + 1) (φ j + 1))).2
  have hφ_step : ∀ j : ℕ, φ j < φ (j + 1) := by
    intro j
    -- The recursive cutoff `φ j + 1` enforces strict growth of the extracted subsequence.
    have hLe : φ j + 1 ≤ φ (j + 1) :=
      by
        simpa [φ] using
          (Classical.choose_spec (hChoose (j + 1) (φ j + 1))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ j)) hLe
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ hφ_step
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨N, hNε⟩ : ∃ N : ℕ, 1 / (N + 1 : ℝ) < ε :=
    exists_nat_one_div_lt hε
  refine ⟨N, ?_⟩
  intro j hj
  have hSmall : u (φ j) < 1 / (j + 1 : ℝ) := hφ_small j
  have hFracLe : 1 / (j + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    -- The benchmark sequence `1 / (j + 1)` is decreasing, so the chosen tail stays below
    -- the fixed `N`-benchmark.
    exact
      one_div_le_one_div_of_le
        (by positivity : 0 < (N + 1 : ℝ))
        (by
          exact_mod_cast Nat.succ_le_succ hj)
  have hlt : u (φ j) < ε := lt_of_lt_of_le hSmall (le_trans hFracLe hNε.le)
  have hnonneg : 0 ≤ u (φ j) := hu_nonneg (φ j)
  -- Convert the explicit positive upper bound to the metric formulation at `0`.
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hlt

/-- Helper for Chapter13 Theorem 13.6.8: once the shifted source residual tail carries the
explicit real-valued coboundedness witness, `Filter.liminf = 0` yields a strictly increasing
subsequence along which the residual tends to `0`. -/
private theorem NoStep2Run.existsResidualVanishingSubsequence_of_liminf_eq_zero_of_isCoboundedUnder
    (method : @NoStep2Run m n)
    (hResidualCobounded :
      Filter.atTop.IsCoboundedUnder
        (· ≥ ·)
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)))
    (hLiminf :
      Filter.liminf
          (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
          Filter.atTop = 0) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto
          (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
          atTop
          (nhds 0) := by
  -- Reuse the generic real-valued liminf extraction on the textbook residual tail.
  simpa [Function.comp_def] using
    existsStrictMonoSubsequence_tendsto_zero_of_liminf_eq_zero
      (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
      (fun k ↦ projectedGradientResidual_nonneg method.toPowellYuanTrustRegionMethod (k + 1))
      hResidualCobounded
      hLiminf

/-- Helper for Chapter13 Theorem 13.6.8: the residual-vanishing subsequence can be passed
through compactness of `ω` so that one single shifted subsequence both converges in the iterate
space and drives the textbook source residual to `0`. -/
private theorem NoStep2Run.existsConvergentShiftedSubsequence_of_liminf_eq_zero
    (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362)
    (hResidualCobounded :
      Filter.atTop.IsCoboundedUnder
        (· ≥ ·)
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)))
    (hLiminf :
      Filter.liminf
          (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
          Filter.atTop = 0) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ h1362.omega ∧
        ∃ φ : ℕ → ℕ,
          StrictMono φ ∧
            Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) ∧
              Tendsto
                (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
                atTop
                (nhds 0) := by
  rcases method.existsResidualVanishingSubsequence_of_liminf_eq_zero_of_isCoboundedUnder
      hResidualCobounded
      hLiminf with
    ⟨ψ, hψ, hψResidual⟩
  have hCompact : IsCompact h1362.omega :=
    isCompact_omega_of_satisfiesAssumption1362 h1362
  have hShiftedPsiInOmega :
      ∀ k : ℕ, method.iterate (ψ k + 1) ∈ h1362.omega := by
    intro k
    exact h1362.iterate_mem_omega (ψ k + 1) (Nat.succ_le_succ (Nat.zero_le (ψ k)))
  rcases hCompact.tendsto_subseq hShiftedPsiInOmega with
    ⟨xStar, hxStar, χ, hχ, hχTendsto⟩
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hIterTendsto :
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) := by
    -- Reindex the compactness subsequence onto the single composed map `φ`.
    simpa [φ, Function.comp_def] using hχTendsto
  have hResidualTendsto :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0) := by
    -- The residual limit survives passage to the convergent subsubsequence.
    simpa [φ, Function.comp_def] using hψResidual.comp hχ.tendsto_atTop
  exact ⟨xStar, hxStar, φ, hφ, hIterTendsto, hResidualTendsto⟩

/-- Helper for Chapter13 Theorem 13.6.8: if the shifted source residual tends to `0` along a
subsequence, then the constraint-residual norms along that same shifted subsequence also tend to
`0`. -/
private theorem NoStep2Run.tendsto_constraintResidualNorm_of_tendsto_projectedGradientResidual
    (method : @NoStep2Run m n)
    {φ : ℕ → ℕ}
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ ‖method.constraintResidual (φ k + 1)‖)
      atTop
      (nhds 0) := by
  have hUpper :
      ∀ k : ℕ,
        ‖method.constraintResidual (φ k + 1)‖ ≤
          method.projectedGradientResidualAt (φ k + 1) := by
    -- Unfold the source residual once and discard the nonnegative projector-gradient term.
    intro k
    rw [method.projectedGradientResidualAt_eq (φ k + 1)]
    have hProjectorNonneg :
        0 ≤
          ‖Matrix.toEuclideanLin (method.projectedGradientProjectorAt (φ k + 1))
              (method.gradient (φ k + 1))‖ := norm_nonneg _
    linarith
  -- Squeeze the constraint-residual norms between the constant zero tail and the vanishing
  -- source residual tail.
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      hResidual
      (fun k ↦ norm_nonneg _)
      hUpper

/-- Helper for Chapter13 Theorem 13.6.8: if a shifted iterate subsequence converges and the
source residual on that same shifted subsequence tends to `0`, then any continuity export for the
constraint residual map forces the subsequence limit to be feasible. -/
private theorem NoStep2Run.constraintResidualAt_eq_zero_of_convergentShiftedIterateResidual
    (method : @NoStep2Run m n)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hConstraintResidualCont : Continuous method.constraintResidualAt)
    (hIter :
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0)) :
    method.constraintResidualAt xStar = 0 := by
  have hConstraintSeq :
      Tendsto
        (fun k : ℕ ↦ method.constraintResidualAt (method.iterate (φ k + 1)))
        atTop
        (nhds (method.constraintResidualAt xStar)) := by
    -- Continuity transports the iterate convergence to convergence of the constraint residual
    -- vectors themselves.
    have hConstraintResidualContAt : ContinuousAt method.constraintResidualAt xStar :=
      hConstraintResidualCont.continuousAt
    exact hConstraintResidualContAt.tendsto.comp hIter
  have hConstraintNorm :
      Tendsto
        (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖)
        atTop
        (nhds ‖method.constraintResidualAt xStar‖) := by
    -- Taking norms preserves the limit of the constraint residual vectors.
    exact continuous_norm.tendsto (method.constraintResidualAt xStar) |>.comp hConstraintSeq
  have hConstraintNormEq :
      (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖) =
        (fun k : ℕ ↦ ‖method.constraintResidual (φ k + 1)‖) := by
    -- Normalize the subsequence surface back to the recorded stage residuals.
    funext k
    have hk : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le (φ k))
    rw [method.constraintResidual_eq_at hk]
  have hConstraintNormZero :
      Tendsto
        (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖)
        atTop
        (nhds 0) := by
    -- Reuse the source-residual squeeze lemma on the same shifted subsequence.
    simpa [hConstraintNormEq] using
      method.tendsto_constraintResidualNorm_of_tendsto_projectedGradientResidual hResidual
  have hNormZero : ‖method.constraintResidualAt xStar‖ = 0 := by
    -- The same norm sequence cannot converge to two different real limits.
    exact tendsto_nhds_unique hConstraintNorm hConstraintNormZero
  exact norm_eq_zero.mp hNormZero

/-- Helper for Chapter13 Theorem 13.6.8: if the shifted iterates stay in the compact source set
`ω`, then `ContinuousOn` of the constraint residual on `ω` already suffices to make the
residual-vanishing subsequence limit feasible. -/
private theorem NoStep2Run.constraintResidualAt_eq_zero_of_shiftedResidualWithinOmega
    (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hxStar : xStar ∈ h1362.omega)
    (hConstraintResidualCont : ContinuousOn method.constraintResidualAt h1362.omega)
    (hIter :
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0)) :
    method.constraintResidualAt xStar = 0 := by
  have hIterWithin :
      Tendsto
        (fun k : ℕ ↦ method.iterate (φ k + 1))
        atTop
        (nhdsWithin xStar h1362.omega) := by
    -- The shifted iterates always lie in `ω`, so the ambient convergence upgrades to
    -- convergence within the compact source set.
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact hIter
    · exact Filter.Eventually.of_forall fun k ↦
        h1362.iterate_mem_omega (φ k + 1) (Nat.succ_le_succ (Nat.zero_le (φ k)))
  have hConstraintSeq :
      Tendsto
        (fun k : ℕ ↦ method.constraintResidualAt (method.iterate (φ k + 1)))
        atTop
        (nhds (method.constraintResidualAt xStar)) := by
    -- Restrict continuity to `ω` and then pass the convergent subsequence through the residual
    -- map on that neighborhood.
    exact (hConstraintResidualCont xStar hxStar).tendsto.comp hIterWithin
  have hConstraintNorm :
      Tendsto
        (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖)
        atTop
        (nhds ‖method.constraintResidualAt xStar‖) := by
    -- Taking norms preserves the `ContinuousOn` limit obtained above.
    exact continuous_norm.tendsto (method.constraintResidualAt xStar) |>.comp hConstraintSeq
  have hConstraintNormEq :
      (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖) =
        (fun k : ℕ ↦ ‖method.constraintResidual (φ k + 1)‖) := by
    -- Normalize the subsequence surface back to the recorded stage residuals.
    funext k
    have hk : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le (φ k))
    rw [method.constraintResidual_eq_at hk]
  have hConstraintNormZero :
      Tendsto
        (fun k : ℕ ↦ ‖method.constraintResidualAt (method.iterate (φ k + 1))‖)
        atTop
        (nhds 0) := by
    -- Reuse the residual squeeze lemma on the same shifted subsequence.
    simpa [hConstraintNormEq] using
      method.tendsto_constraintResidualNorm_of_tendsto_projectedGradientResidual hResidual
  have hNormZero : ‖method.constraintResidualAt xStar‖ = 0 := by
    -- The norm of the limit residual is pinned down by uniqueness of limits.
    exact tendsto_nhds_unique hConstraintNorm hConstraintNormZero
  exact norm_eq_zero.mp hNormZero

/-- Helper for Chapter13 Theorem 13.6.8: the `ContinuousOn` feasibility bridge above upgrades the
limit of a residual-vanishing shifted subsequence to a feasible point of the attached constrained
problem `(13.4.1)`-`(13.4.2)`. -/
private theorem NoStep2Run.mem_constrainedOptimizationProblem_of_shiftedResidualWithinOmega
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1362 : method.satisfiesAssumption1362)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hxStar : xStar ∈ h1362.omega)
    (hConstraintResidualCont : ContinuousOn method.constraintResidualAt h1362.omega)
    (hIter :
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0)) :
    xStar.ofLp ∈ method.constrainedOptimizationProblem objective := by
  have hConstraintZero :
      method.constraintResidualAt xStar = 0 :=
    method.constraintResidualAt_eq_zero_of_shiftedResidualWithinOmega
      h1362
      hxStar
      hConstraintResidualCont
      hIter
      hResidual
  rw [ConstrainedOptimizationProblem.mem_iff]
  constructor
  · -- Every equality constraint is exactly one coordinate of the vanishing residual vector.
    intro i hi
    have hiCoord :
        method.constraintResidualAt xStar i = 0 := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hConstraintZero
    simpa [PowellYuanTrustRegionMethod.constrainedOptimizationProblem] using hiCoord
  · -- The attached problem has no inequality constraints.
    intro i hi
    simp at hi

/-- Helper for Chapter13 Theorem 13.6.8: once the shifted source residual has an explicit
real-valued coboundedness witness, the liminf branch already produces a feasible accumulation
point and a single shifted subsequence along which both the iterates and the residual converge. -/
private theorem NoStep2Run.existsFeasibleAccumulationPoint_of_liminf_eq_zero_of_isCoboundedUnder
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1362 : method.satisfiesAssumption1362)
    (hConstraintResidualCont : ContinuousOn method.constraintResidualAt h1362.omega)
    (hResidualCobounded :
      Filter.atTop.IsCoboundedUnder
        (· ≥ ·)
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)))
    (hLiminf :
      Filter.liminf
          (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
          Filter.atTop = 0) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar.ofLp ∈ method.constrainedOptimizationProblem objective ∧
        ∃ φ : ℕ → ℕ,
          StrictMono φ ∧
            Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) ∧
              Tendsto
                (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
                atTop
                (nhds 0) := by
  rcases method.existsConvergentShiftedSubsequence_of_liminf_eq_zero
      h1362
      hResidualCobounded
      hLiminf with
    ⟨xStar, hxStar, φ, hφ, hIter, hResidual⟩
  have hxFeasible :
      xStar.ofLp ∈ method.constrainedOptimizationProblem objective :=
    method.mem_constrainedOptimizationProblem_of_shiftedResidualWithinOmega
      objective
      h1362
      hxStar
      hConstraintResidualCont
      hIter
      hResidual
  exact ⟨xStar, hxFeasible, φ, hφ, hIter, hResidual⟩

/-- Helper for Chapter13 Theorem 13.6.8: the liminf branch can be packaged without losing the
limit-point membership `xStar ∈ ω`, so the later `ContinuousOn` transport stays on the compact
source set recorded by Assumption 13.6.2. -/
theorem NoStep2Run.existsFeasibleOmegaAccumulationPoint_of_liminf_eq_zero
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1362 : method.satisfiesAssumption1362)
    (hConstraintResidualCont : ContinuousOn method.constraintResidualAt h1362.omega)
    (hResidualCobounded :
      Filter.atTop.IsCoboundedUnder
        (· ≥ ·)
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)))
    (hLiminf :
      Filter.liminf
          (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
          Filter.atTop = 0) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ h1362.omega ∧
        xStar.ofLp ∈ method.constrainedOptimizationProblem objective ∧
          ∃ φ : ℕ → ℕ,
            StrictMono φ ∧
              Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) ∧
                Tendsto
                  (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
                  atTop
                  (nhds 0) := by
  -- Keep the compactness witness `xStar ∈ ω` from the convergent subsequence package and add
  -- feasibility using the `ContinuousOn` bridge on that same compact source set.
  rcases method.existsConvergentShiftedSubsequence_of_liminf_eq_zero
      h1362
      hResidualCobounded
      hLiminf with
    ⟨xStar, hxStar, φ, hφ, hIter, hResidual⟩
  have hxFeasible :
      xStar.ofLp ∈ method.constrainedOptimizationProblem objective :=
    method.mem_constrainedOptimizationProblem_of_shiftedResidualWithinOmega
      objective
      h1362
      hxStar
      hConstraintResidualCont
      hIter
      hResidual
  exact ⟨xStar, hxStar, hxFeasible, φ, hφ, hIter, hResidual⟩

/-- Helper for Chapter13 Theorem 13.6.8: matrix multiplication under `Matrix.toEuclideanLin`
matches composition of the two matrix actions. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  -- Evaluate the composed matrix action coordinatewise.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter13 Theorem 13.6.8: changing the `DecidableEq` witness does not alter a
Euclidean basis vector. -/
private theorem euclideanSingle_eq_of_decidableEq
    {ι : Type} (d₁ d₂ : DecidableEq ι) (j : ι) (c : ℝ) :
    @EuclideanSpace.single ι ℝ _ d₁ j c = @EuclideanSpace.single ι ℝ _ d₂ j c := by
  -- Compare the two point-mass vectors coordinatewise.
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- Helper abbreviation for the Euclidean linear action attached to a real matrix. -/
private abbrev stageEuclideanLin
    (A : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin

/-- Helper abbreviation for the orthogonal range projection attached to a real matrix. -/
private abbrev stageRangeProjection
    (A : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] stageEuclideanLin A |>.range :=
  (stageEuclideanLin A).range.orthogonalProjectionOnto

/-- Helper abbreviation for the chosen kernel-complement/range equivalence attached to a real
matrix. -/
private abbrev stageKerComplementEquivRange
    (A : Matrix (Fin n) (Fin m) ℝ) :
    (stageEuclideanLin A).kerᗮ ≃ₗ[ℝ] stageEuclideanLin A |>.range :=
  LinearMap.kerComplementEquivRange
    (stageEuclideanLin A)
    ((stageEuclideanLin A).ker.isCompl_orthogonal.symm)

/-- Helper abbreviation for the orthogonal-complement projection attached to a real matrix. -/
private abbrev stageRangeOrthogonalProjection
    (A : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  (stageEuclideanLin A).rangeᗮ |>.starProjection

/-- Helper for Chapter13 Theorem 13.6.8: `Matrix.pseudoinverseMulVec A b` is the canonical
least-norm preimage of the orthogonal projection of `b` onto the range of `A.toEuclideanLin`. -/
private theorem realPseudoinverseMulVec_eq_projectedPreimage
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.pseudoinverseMulVec A b =
      ((((stageKerComplementEquivRange A).symm
          (stageRangeProjection A b) :
          (stageEuclideanLin A).kerᗮ) : EuclideanSpace ℝ (Fin m))) := by
  let F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (A⁺).toEuclideanLin
  let G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (((stageEuclideanLin A).kerᗮ).subtype) ∘ₗ
      ((stageKerComplementEquivRange A).symm.toLinearMap ∘ₗ
        (stageRangeProjection A).toLinearMap)
  have hsingle :
      ∀ j : Fin n, F (EuclideanSpace.single j (1 : ℝ)) = G (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    ext i
    -- Compare the two linear maps on the standard basis vectors.
    calc
      F (EuclideanSpace.single j (1 : ℝ)) i = (A⁺) i j := by
        simp [F, Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single,
          PiLp.toLp_apply]
      _ =
          ((((stageKerComplementEquivRange A).symm
              (stageRangeProjection A (EuclideanSpace.single j (1 : ℝ))) :
              (stageEuclideanLin A).kerᗮ) :
              EuclideanSpace ℝ (Fin m)) i) := by
            classical
            simp only [Matrix.pseudoinverse]
            rw [euclideanSingle_eq_of_decidableEq _ _ j (1 : ℝ)]
            rfl
      _ = G (EuclideanSpace.single j (1 : ℝ)) i := by
        simp [G]
  have hsum :
      ∀ x : EuclideanSpace ℝ (Fin n),
        x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
    intro x
    ext k
    symm
    simp [EuclideanSpace.single, Pi.single_apply]
  -- Since both sides are linear and agree on the standard basis, they agree everywhere.
  calc
    Matrix.pseudoinverseMulVec A b = F b := rfl
    _ = G b := by
      rw [hsum b]
      simp [F, G, hsingle, map_sum]
    _ =
        ((((stageKerComplementEquivRange A).symm
            (stageRangeProjection A b) :
            (stageEuclideanLin A).kerᗮ) : EuclideanSpace ℝ (Fin m))) := by
      simp [G]

/-- Helper for Chapter13 Theorem 13.6.8: applying `A.toEuclideanLin` to the real canonical
pseudoinverse image of `b` recovers the range projection of `b`. -/
private theorem realToEuclideanLin_pseudoinverseMulVec
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    stageEuclideanLin A (Matrix.pseudoinverseMulVec A b) =
      stageRangeProjection A b := by
  -- Rewrite to the explicit projected preimage and apply the forward range equivalence.
  rw [realPseudoinverseMulVec_eq_projectedPreimage]
  exact congrArg Subtype.val
    ((stageKerComplementEquivRange A).apply_symm_apply
      (stageRangeProjection A b))

/-- Helper for Chapter13 Theorem 13.6.8: applying the Powell-Yuan projector gives the orthogonal
complement component of the input vector. -/
private theorem powellYuanProjector_apply_eq_sub_rangeProjection
    (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (powellYuanProjector A) v =
      stageRangeOrthogonalProjection A v := by
  -- Normalize `P̄[A] v` to `v - proj_range v`, then identify that with the orthogonal-complement
  -- projection.
  rw [powellYuanProjector_eq]
  calc
    Matrix.toEuclideanLin ((1 : Matrix (Fin n) (Fin n) ℝ) - A * A⁺) v
        = v - Matrix.toEuclideanLin (A * A⁺) v := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = v - A.toEuclideanLin (Matrix.pseudoinverseMulVec A v) := by
          rw [toEuclideanLin_mul_apply]
          rfl
    _ = v - stageRangeProjection A v := by
          rw [realToEuclideanLin_pseudoinverseMulVec]
    _ = stageRangeOrthogonalProjection A v := by
          simpa [stageRangeOrthogonalProjection] using
            ((stageEuclideanLin A).range.starProjection_orthogonal_val v).symm

/-- Helper for Chapter13 Theorem 13.6.8: the Powell-Yuan projector is an orthogonal projection,
so applying it cannot increase the norm. -/
private theorem powellYuanProjector_norm_apply_le
    (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (powellYuanProjector A) v‖ ≤ ‖v‖ := by
  -- Rewrite to the orthogonal-complement projection and apply its norm contraction.
  rw [powellYuanProjector_apply_eq_sub_rangeProjection]
  simpa [stageRangeOrthogonalProjection] using
    ((stageEuclideanLin A).rangeᗮ).norm_starProjection_apply_le v

/-- Helper for Chapter13 Theorem 13.6.8: full column rank forces the Euclidean action of a stage
Jacobian to have trivial kernel. -/
theorem ker_toEuclideanLin_eq_bot_of_fullColumnRank
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : Matrix.rank A = m) :
    LinearMap.ker A.toEuclideanLin = ⊥ := by
  -- Convert full column rank into injectivity of the raw matrix action, then transport that
  -- injectivity through the Euclidean-coordinate presentation `toEuclideanLin`.
  have hNullity : Matrix.rank A + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = m := by
    simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hKerFinrank : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
    omega
  have hMulVecKerBot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hKerFinrank
  have hMulVecInj : Function.Injective A.mulVec := LinearMap.ker_eq_bot.mp hMulVecKerBot
  refine LinearMap.ker_eq_bot.2 ?_
  intro x y hxy
  have hxyMulVecZero : A *ᵥ WithLp.ofLp (x - y) = 0 := by
    have hxyMulVec :
        A *ᵥ WithLp.ofLp x = A *ᵥ WithLp.ofLp y := by
      apply WithLp.toLp_injective 2
      simpa [Matrix.toEuclideanLin_apply] using hxy
    simpa [Matrix.mulVec_sub, hxyMulVec]
  have hxyUnderlyingZero : WithLp.ofLp (x - y) = 0 := by
    have hEq : A *ᵥ WithLp.ofLp (x - y) = A *ᵥ 0 := by
      simpa using hxyMulVecZero
    exact hMulVecInj hEq
  have hxyZero : x - y = 0 := by
    simpa using congrArg (WithLp.toLp 2) hxyUnderlyingZero
  exact sub_eq_zero.mp hxyZero

/-- Helper for Chapter13 Theorem 13.6.8: under full column rank, the canonical pseudoinverse is a
left inverse of the Euclidean Jacobian action. -/
private theorem pseudoinverseMulVec_apply_toEuclideanLin_eq_self_of_fullColumnRank
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : Matrix.rank A = m)
    (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.pseudoinverseMulVec A (A.toEuclideanLin x) = x := by
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ :=
    ker_toEuclideanLin_eq_bot_of_fullColumnRank A hA
  have hx_orth : x ∈ (stageEuclideanLin A).kerᗮ := by
    -- When the kernel is trivial, every vector lies in its orthogonal complement.
    simpa [hker]
  -- Rewrite the pseudoinverse image to the chosen kernel-complement preimage.
  rw [realPseudoinverseMulVec_eq_projectedPreimage]
  have hproj :
      stageRangeProjection A (stageEuclideanLin A x) =
        ⟨stageEuclideanLin A x, ⟨x, rfl⟩⟩ := by
    -- The image `A x` already lies in the range, so projection fixes it.
    simpa [stageRangeProjection] using
      (stageEuclideanLin A).range.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨stageEuclideanLin A x, ⟨x, rfl⟩⟩
  rw [hproj]
  apply LinearMap.ker_eq_bot.mp hker
  -- Both sides have the same image under `A.toEuclideanLin`, so injectivity closes the proof.
  exact congrArg Subtype.val
    ((stageKerComplementEquivRange A).apply_symm_apply
      ⟨stageEuclideanLin A x, ⟨x, rfl⟩⟩)

/-- Helper for Chapter13 Theorem 13.6.8: full column rank gives the matrix identity
`A⁺ * A = 1` for the canonical pseudoinverse. -/
theorem pseudoinverse_mul_self_of_fullColumnRank
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : Matrix.rank A = m) :
    A⁺ * A = 1 := by
  -- Evaluate the left-inverse identity on each standard basis vector, then read one coordinate.
  ext i j
  have hBasis :=
    congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
      (pseudoinverseMulVec_apply_toEuclideanLin_eq_self_of_fullColumnRank A hA
        (EuclideanSpace.single j (1 : ℝ)))
  change (A⁺ *ᵥ A.col j) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  simpa [Matrix.one_apply] using hBasis

/-- Helper for Chapter13 Theorem 13.6.8: compactness of `ω` and continuity of the residual and
gradient maps give a uniform upper bound on the shifted source residual tail. -/
theorem NoStep2Run.projectedGradientResidual_isCoboundedUnder_of_compactContinuity
    (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362)
    (hConstraintResidualCont : ContinuousOn method.constraintResidualAt h1362.omega)
    (hGradientCont : ContinuousOn method.gradientAt h1362.omega) :
    Filter.atTop.IsCoboundedUnder
      (· ≥ ·)
      (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) := by
  have hCompact : IsCompact h1362.omega :=
    isCompact_omega_of_satisfiesAssumption1362 h1362
  obtain ⟨cres, hcres⟩ :=
    hCompact.exists_bound_of_continuousOn hConstraintResidualCont
  obtain ⟨cgrad, hcgrad⟩ :=
    hCompact.exists_bound_of_continuousOn hGradientCont
  -- Bound the shifted residual tail termwise on the compact source set `ω`.
  have hBound :
      ∀ k : ℕ, method.projectedGradientResidualAt (k + 1) ≤ cres + cgrad := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hkOmega : method.iterate (k + 1) ∈ h1362.omega :=
      h1362.iterate_mem_omega (k + 1) hk1
    have hConstraintBound :
        ‖method.constraintResidual (k + 1)‖ ≤ cres := by
      simpa [method.constraintResidual_eq_at hk1] using hcres _ hkOmega
    have hGradientBound :
        ‖method.gradient (k + 1)‖ ≤ cgrad := by
      simpa [method.gradient_eq_at hk1] using hcgrad _ hkOmega
    have hProjectorBound :
        ‖Matrix.toEuclideanLin (method.projectedGradientProjectorAt (k + 1))
            (method.gradient (k + 1))‖ ≤
          ‖method.gradient (k + 1)‖ := by
      simpa [method.projectedGradientProjectorAt_eq (k + 1)] using
        powellYuanProjector_norm_apply_le
          (method.constraintJacobian (k + 1))
          (method.gradient (k + 1))
    rw [method.projectedGradientResidualAt_eq (k + 1)]
    linarith
  exact
    projectedGradientResidual_isCoboundedUnder_of_uniformBound
      method.toPowellYuanTrustRegionMethod
      hBound


end PowellYuanTrustRegionMethod

end
