/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_4_1
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

open Filter
open Chapter14
open scoped BigOperators

section

variable {n : ℕ}

namespace EpigraphCuttingPlaneMethod

def sourceLinearProgramFeasibleSet
    (method : EpigraphCuttingPlaneMethod n) (k : ℕ) :
    Set (ℝ × Chapter14.Point n) :=
  epigraphCuttingPlaneFeasibleSet method.objective method.feasibleSet
    method.iterate method.subgradient k

/-- Helper for Chapter14 Theorem 14.4.2: adding more affine cuts can only shrink the feasible
region of the source Step-3 linear program. -/
lemma sourceLinearProgramFeasibleSet_antitone
    (method : EpigraphCuttingPlaneMethod n) :
    Antitone method.sourceLinearProgramFeasibleSet := by
  intro k l hkl p hp
  rcases hp with ⟨hp_feasible, hp_cuts⟩
  refine ⟨hp_feasible, ?_⟩
  -- Any cut constraint valid up to stage `l` is still valid at the earlier stage `k ≤ l`.
  intro i hi1 hik
  exact hp_cuts i hi1 (le_trans hik hkl)

/-- Helper for Chapter14 Theorem 14.4.2: every feasible point of the original problem gives an
upper bound for each recorded source-LP lower value. -/
lemma lowerValue_le_objective_of_mem_feasibleSet
    (method : EpigraphCuttingPlaneMethod n) {k : ℕ}
    (hk : 1 ≤ k)
    {y : Chapter14.Point n}
    (hy : y ∈ method.feasibleSet) :
    method.lowerValue (k + 1) ≤ method.objective y := by
  have htest_feasible :
      (method.objective y, y) ∈ method.sourceLinearProgramFeasibleSet k := by
    refine ⟨hy, ?_⟩
    -- Every stored affine cut underestimates the true convex objective on the feasible set.
    intro i hi1 hik
    exact (Chapter14.isSubgradientAt_iff
      method.objective
      (method.iterate i)
      (method.subgradient i)).1
      (method.subgradient_mem_at hi1) y
  have hmin :
      IsMinOn
        Prod.fst
        (method.sourceLinearProgramFeasibleSet k)
        (method.lowerValue (k + 1), method.iterate (k + 1)) :=
    (method.linearProgram_step hk).2
  rw [isMinOn_iff] at hmin
  -- Compare the recorded minimizer with the feasible test pair `(method.objective y, y)`.
  simpa using hmin (method.objective y, y) htest_feasible

/-- Helper for Chapter14 Theorem 14.4.2: each recorded lower value is bounded above by the true
optimal value `method.optimalValue`. -/
lemma lowerValue_le_optimalValue
    (method : EpigraphCuttingPlaneMethod n) {k : ℕ}
    (hk : 1 ≤ k) :
    method.lowerValue (k + 1) ≤ method.optimalValue := by
  rw [method.optimalValue_eq_sInf_image]
  refine le_csInf ?_ ?_
  · refine ⟨method.objective method.initialPoint, ?_⟩
    exact ⟨method.initialPoint, method.initialPoint_mem, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact lowerValue_le_objective_of_mem_feasibleSet method hk hy

/-- Helper for Chapter14 Theorem 14.4.2: the monotone lower-value tail is uniformly bounded above
by `method.optimalValue`. -/
lemma lowerValue_tail_bddAbove_optimalValue
    (method : EpigraphCuttingPlaneMethod n) :
    BddAbove ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0) := by
  refine ⟨method.optimalValue, ?_⟩
  rintro _ ⟨k, _, rfl⟩
  -- Stage `k + 1` always contributes a valid recorded lower value.
  exact lowerValue_le_optimalValue method (Nat.succ_le_succ (Nat.zero_le k))

/-- Helper for Chapter14 Theorem 14.4.2: the monotone lower-value tail converges to the supremum
of its range on `Set.Ici 0`. -/
lemma lowerValue_tail_tendsto_csSup
    (method : EpigraphCuttingPlaneMethod n) :
    Tendsto
      (fun k : ℕ ↦ method.lowerValue (k + 2))
      atTop
      (nhds (sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0))) := by
  -- Apply real monotone convergence to the lower-value tail on `Set.Ici 0`.
  have hmono : MonotoneOn (fun k : ℕ ↦ method.lowerValue (k + 2)) (Set.Ici 0) := by
    intro k _ l _ hkl
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hl : 1 ≤ l + 1 := Nat.succ_le_succ (Nat.zero_le l)
    have hfeas_l :
        (method.lowerValue (l + 2), method.iterate (l + 2)) ∈
          method.sourceLinearProgramFeasibleSet (k + 1) := by
      exact (sourceLinearProgramFeasibleSet_antitone method (Nat.succ_le_succ hkl))
        ((method.linearProgram_step hl).1)
    have hmin :
        IsMinOn
          Prod.fst
          (method.sourceLinearProgramFeasibleSet (k + 1))
          (method.lowerValue (k + 2), method.iterate (k + 2)) :=
      (method.linearProgram_step hk).2
    rw [isMinOn_iff] at hmin
    simpa using hmin
      (method.lowerValue (l + 2), method.iterate (l + 2))
      hfeas_l
  exact Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
    hmono
    (lowerValue_tail_bddAbove_optimalValue method)

/-- Helper for Chapter14 Theorem 14.4.2: every polyhedral feasible set in Algorithm 14.4.1 is
closed. -/
lemma isClosed_linearlyConstrainedPolyhedron
    {m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Chapter14.Point m) :
    IsClosed (linearlyConstrainedPolyhedron A b : Set (Chapter14.Point n)) := by
  have hset :
      linearlyConstrainedPolyhedron A b =
        ⋂ i : Fin m, {x : Chapter14.Point n | b i ≤ ∑ j : Fin n, A j i * x j} := by
    ext x
    simp [linearlyConstrainedPolyhedron, Matrix.mulVec, dotProduct]
  rw [hset]
  refine isClosed_iInter fun i ↦ ?_
  have hcont :
      Continuous fun x : Chapter14.Point n ↦ ∑ j : Fin n, A j i * x j := by
    simpa using
      continuous_finsetSum
        (s := Finset.univ)
        (f := fun j : Fin n ↦ fun x : Chapter14.Point n ↦ A j i * x j)
        (fun j _ ↦ continuous_const.mul
          (@PiLp.continuous_apply 2 (Fin n) (fun _ : Fin n ↦ ℝ) _ j))
  -- Each defining half-space is the preimage of the closed ray `Ici (b i)`.
  simpa [Set.preimage] using (isClosed_Ici.preimage hcont)

/-- Helper for Chapter14 Theorem 14.4.2: the feasible set `S` carried by a source-faithful run is
closed because Algorithm 14.4.1 assumes it is polyhedral. -/
lemma isClosed_feasibleSet
    (method : EpigraphCuttingPlaneMethod n) :
    IsClosed method.feasibleSet := by
  rcases method.feasibleSet_polyhedral with ⟨m, A, b, hpoly⟩
  rw [hpoly]
  exact isClosed_linearlyConstrainedPolyhedron A b

/-- Helper for Chapter14 Theorem 14.4.2: every convergent subsequential limit of the recorded
iterates stays in the feasible set `S`. -/
lemma accumulationPoint_mem_feasibleSet
    (method : EpigraphCuttingPlaneMethod n)
    {xStar : Chapter14.Point n} {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.feasibleSet := by
  have hsubseq_mem : ∀ k : ℕ, method.iterate (φ k + 1) ∈ method.feasibleSet := by
    intro k
    by_cases hk0 : φ k = 0
    · -- When the subsequence hits stage `1`, feasibility comes from the initial point.
      simpa [hk0, method.iterate_one] using method.initialPoint_mem
    · -- Otherwise the subsequence term is a later Step-3 iterate, hence feasible.
      have hkpos : 1 ≤ φ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      simpa using method.iterate_succ_mem_feasibleSet hkpos
  -- Closedness of the feasible set lets us pass subsequence feasibility to the limit.
  exact (isClosed_feasibleSet method).mem_of_tendsto
    hxStar
    (Filter.Eventually.of_forall hsubseq_mem)

/-- Auxiliary monotonicity lemma for the cutting-plane lower-value tail
`k ↦ method.lowerValue (k + 2)`. -/
theorem lowerValue_tail_monotone
    (method : EpigraphCuttingPlaneMethod n) :
    Monotone (fun k : ℕ ↦ method.lowerValue (k + 2)) := by
  intro k l hkl
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hl : 1 ≤ l + 1 := Nat.succ_le_succ (Nat.zero_le l)
  have hfeas_l :
      (method.lowerValue (l + 2), method.iterate (l + 2)) ∈
        method.sourceLinearProgramFeasibleSet (k + 1) := by
    -- The later recorded solution remains feasible for every earlier source LP.
    exact (sourceLinearProgramFeasibleSet_antitone method (Nat.succ_le_succ hkl))
      ((method.linearProgram_step hl).1)
  have hmin :
      IsMinOn
        Prod.fst
        (method.sourceLinearProgramFeasibleSet (k + 1))
        (method.lowerValue (k + 2), method.iterate (k + 2)) :=
    (method.linearProgram_step hk).2
  rw [isMinOn_iff] at hmin
  -- Evaluate the earlier minimizer against the later feasible solution pair.
  simpa using hmin
    (method.lowerValue (l + 2), method.iterate (l + 2))
    hfeas_l

/-- Helper for Chapter14 Theorem 14.4.2: the tail lower-value supremum is still bounded above by
the true optimal value `method.optimalValue`. -/
lemma tailSup_le_optimalValue
    (method : EpigraphCuttingPlaneMethod n) :
    sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0) ≤ method.optimalValue := by
  have htail_nonempty :
      (((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0) : Set ℝ).Nonempty := by
    refine ⟨method.lowerValue 2, ?_⟩
    exact ⟨0, by simp, by simp⟩
  -- Every tail term is already bounded above by `method.optimalValue`.
  exact csSup_le htail_nonempty fun y hy ↦ by
    rcases hy with ⟨k, _, rfl⟩
    exact lowerValue_le_optimalValue method (Nat.succ_le_succ (Nat.zero_le k))

/-- Helper for Chapter14 Theorem 14.4.2: every fixed historical affine cut, evaluated at an
accumulation point of a strictly monotone subsequence, is bounded above by the tail supremum of
the recorded lower values. -/
lemma fixedCut_le_tailSup_of_subsequence
    (method : EpigraphCuttingPlaneMethod n)
    {xStar : Chapter14.Point n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    {i : ℕ}
    (hi : 1 ≤ i) :
    cuttingPlaneAffineMinorant
        method.objective
        (method.iterate i)
        (method.subgradient i)
        xStar ≤
      sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0) := by
  let tailSup : ℝ := sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0)
  let fixedCut : Chapter14.Point n → ℝ :=
    fun y ↦
      cuttingPlaneAffineMinorant
        method.objective
        (method.iterate i)
        (method.subgradient i)
        y
  have hfixedCut_cont : Continuous fixedCut := by
    -- The historical cut is affine in the evaluation point `y`.
    have hcont :
        Continuous
          (fun y : Chapter14.Point n ↦
            method.objective (method.iterate i) +
              inner ℝ (method.subgradient i) (y - method.iterate i)) := by
      fun_prop
    simpa [fixedCut, cuttingPlaneAffineMinorant_apply] using hcont
  have hfixedCut_tendsto :
      Tendsto
        (fun k : ℕ ↦ fixedCut (method.iterate (φ k + 1)))
        atTop
        (nhds (fixedCut xStar)) :=
    hfixedCut_cont.continuousAt.tendsto.comp hxStar
  have hfixedCut_eventually :
      ∀ᶠ k : ℕ in atTop,
        fixedCut (method.iterate (φ k + 1)) ≤ tailSup := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop i] with k hk
    have hstage : 1 ≤ φ k := le_trans hi hk
    have hfeasible :
        (method.lowerValue (φ k + 1), method.iterate (φ k + 1)) ∈
          method.sourceLinearProgramFeasibleSet (φ k) :=
      (method.linearProgram_step hstage).1
    have hcut_le_value :
        fixedCut (method.iterate (φ k + 1)) ≤ method.lowerValue (φ k + 1) := by
      exact hfeasible.2 i hi hk
    have htail_mem :
        method.lowerValue (φ k + 1) ∈ ((fun j : ℕ ↦ method.lowerValue (j + 2)) '' Set.Ici 0) := by
      refine ⟨φ k - 1, Nat.zero_le _, ?_⟩
      have hindex : (φ k - 1) + 2 = φ k + 1 := by
        omega
      simp [hindex]
    have hvalue_le_tailSup :
        method.lowerValue (φ k + 1) ≤ tailSup := by
      exact le_csSup (lowerValue_tail_bddAbove_optimalValue method) htail_mem
    exact le_trans hcut_le_value hvalue_le_tailSup
  -- Pass the eventual fixed-cut bound through the subsequence limit.
  exact
    (isClosed_Iic.mem_of_tendsto hfixedCut_tendsto hfixedCut_eventually :
      fixedCut xStar ∈ Set.Iic tailSup)

/-- Helper for Chapter14 Theorem 14.4.2: the self-cuts sampled along a convergent subsequence
converge to the objective value at the accumulation point. -/
lemma sampledCut_tendsto_objective_of_tendsto_base_eval
    (method : EpigraphCuttingPlaneMethod n)
    {xStar : Chapter14.Point n}
    {xSeq ySeq gSeq : ℕ → Chapter14.Point n}
    (hsub : ∀ k : ℕ, Chapter14.IsSubgradientAt method.objective (xSeq k) (gSeq k))
    (hx : Tendsto xSeq atTop (nhds xStar))
    (hy : Tendsto ySeq atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦
        cuttingPlaneAffineMinorant
          method.objective
          (xSeq k)
          (gSeq k)
          (ySeq k))
      atTop
      (nhds (method.objective xStar)) := by
  let reflected : ℕ → Chapter14.Point n := fun k ↦ (2 : ℝ) • xSeq k - ySeq k
  let lowerApprox : ℕ → ℝ :=
    fun k ↦ 2 * method.objective (xSeq k) - method.objective (reflected k)
  have hobjective_cont : Continuous method.objective := by
    simpa [continuousOn_univ] using method.objective_convex.continuousOn isOpen_univ
  have hxObjective :
      Tendsto (fun k : ℕ ↦ method.objective (xSeq k)) atTop (nhds (method.objective xStar)) :=
    hobjective_cont.continuousAt.tendsto.comp hx
  have hyObjective :
      Tendsto (fun k : ℕ ↦ method.objective (ySeq k)) atTop (nhds (method.objective xStar)) :=
    hobjective_cont.continuousAt.tendsto.comp hy
  have hreflected_tendsto :
      Tendsto reflected atTop (nhds xStar) := by
    have hscaled :
        Tendsto (fun k : ℕ ↦ (2 : ℝ) • xSeq k) atTop (nhds ((2 : ℝ) • xStar)) :=
      (Continuous.const_smul continuous_id (2 : ℝ)).continuousAt.tendsto.comp hx
    have hreflected_limit : (2 : ℝ) • xStar - xStar = xStar := by
      ext j
      simp
      ring
    -- The reflected sequence keeps both arguments synchronized at the common limit `xStar`.
    simpa [reflected, hreflected_limit] using hscaled.sub hy
  have hreflectedObjective :
      Tendsto
        (fun k : ℕ ↦ method.objective (reflected k))
        atTop
        (nhds (method.objective xStar)) :=
    hobjective_cont.continuousAt.tendsto.comp hreflected_tendsto
  have hlowerApprox_tendsto :
      Tendsto lowerApprox atTop (nhds (method.objective xStar)) := by
    have hraw :
        Tendsto
          (fun k : ℕ ↦ 2 * method.objective (xSeq k) - method.objective (reflected k))
          atTop
          (nhds (2 * method.objective xStar - method.objective xStar)) := by
      exact (tendsto_const_nhds.mul hxObjective).sub hreflectedObjective
    have hlowerApprox_limit :
        2 * method.objective xStar - method.objective xStar =
          method.objective xStar := by
      ring
    -- Both the base points and their reflected companions converge to `xStar`.
    simpa [lowerApprox, hlowerApprox_limit] using hraw
  have hlower :
      ∀ k : ℕ,
        lowerApprox k ≤
          cuttingPlaneAffineMinorant
            method.objective
            (xSeq k)
            (gSeq k)
            (ySeq k) := by
    intro k
    have hsub_reflected :
        method.objective (reflected k) ≥
          method.objective (xSeq k) +
            inner ℝ (gSeq k) (reflected k - xSeq k) :=
      (Chapter14.isSubgradientAt_iff
        method.objective
        (xSeq k)
        (gSeq k)).1
        (hsub k)
        (reflected k)
    have hreflected_sub :
        reflected k - xSeq k = xSeq k - ySeq k := by
      ext j
      simp [reflected]
      ring
    have hstep_rev :
        ySeq k - xSeq k = -(xSeq k - ySeq k) := by
      ext j
      simp
    -- Route correction: use the reflected-point squeeze for two synchronized sequences instead of
    -- re-proving a special one-sided self-cut estimate for each later application.
    rw [hreflected_sub] at hsub_reflected
    rw [cuttingPlaneAffineMinorant_apply, hstep_rev, inner_neg_right]
    dsimp [lowerApprox]
    nlinarith
  have hupper :
      ∀ k : ℕ,
        cuttingPlaneAffineMinorant
            method.objective
            (xSeq k)
            (gSeq k)
            (ySeq k) ≤
          method.objective (ySeq k) := by
    intro k
    -- Each sampled cut is still a global affine minorant of the convex objective at `ySeq k`.
    exact (Chapter14.isSubgradientAt_iff
      method.objective
      (xSeq k)
      (gSeq k)).1
      (hsub k)
      (ySeq k)
  -- Squeeze the sampled cuts between the reflected lower approximation and the true objective.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    hlowerApprox_tendsto
    hyObjective
    hlower
    hupper

/-- Helper for Chapter14 Theorem 14.4.2: the self-cuts sampled along a convergent subsequence
converge to the objective value at the accumulation point. -/
lemma subsequenceSelfCut_tendsto_objective
    (method : EpigraphCuttingPlaneMethod n)
    {xStar : Chapter14.Point n} {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦
        cuttingPlaneAffineMinorant
          method.objective
          (method.iterate (φ k + 1))
          (method.subgradient (φ k + 1))
          xStar)
      atTop
      (nhds (method.objective xStar)) := by
  -- Reuse the two-sided cut convergence lemma with the constant evaluation sequence `xStar`.
  simpa using
    sampledCut_tendsto_objective_of_tendsto_base_eval
      method
      (xSeq := fun k : ℕ ↦ method.iterate (φ k + 1))
      (ySeq := fun _ : ℕ ↦ xStar)
      (gSeq := fun k : ℕ ↦ method.subgradient (φ k + 1))
      (hsub := fun k ↦ method.subgradient_mem_at (Nat.succ_le_succ (Nat.zero_le (φ k))))
      hxStar
      tendsto_const_nhds

/-- Helper for Chapter14 Theorem 14.4.2: the objective value at any accumulation point of the
iterate sequence is bounded above by the tail supremum of the recorded lower values. -/
lemma objective_le_tailSup_of_accumulationPoint
    (method : EpigraphCuttingPlaneMethod n)
    {xStar : Chapter14.Point n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    method.objective xStar ≤
      sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0) := by
  let tailSup : ℝ := sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0)
  have hselfCut_tendsto :
    Tendsto
        (fun k : ℕ ↦
          cuttingPlaneAffineMinorant
            method.objective
            (method.iterate (φ k + 1))
            (method.subgradient (φ k + 1))
            xStar)
        atTop
        (nhds (method.objective xStar)) :=
    subsequenceSelfCut_tendsto_objective method hxStar
  by_contra htail
  have hgap : 0 < (method.objective xStar - tailSup) / 2 := by
    have : tailSup < method.objective xStar := lt_of_not_ge htail
    linarith
  have hnear_tail :
      ∀ᶠ k : ℕ in atTop,
        method.objective xStar - (method.objective xStar - tailSup) / 2 <
          cuttingPlaneAffineMinorant
            method.objective
            (method.iterate (φ k + 1))
            (method.subgradient (φ k + 1))
            xStar := by
    -- A late sampled self-cut must sit strictly above the midpoint between `tailSup` and `f xStar`.
    exact hselfCut_tendsto (Ioi_mem_nhds (by linarith [hgap]))
  rcases hnear_tail.exists_forall_of_atTop with ⟨K, hK⟩
  have hlate :
      method.objective xStar - (method.objective xStar - tailSup) / 2 <
        cuttingPlaneAffineMinorant
          method.objective
          (method.iterate (φ K + 1))
          (method.subgradient (φ K + 1))
          xStar :=
    hK K le_rfl
  have hcut_le_tailSup :
      cuttingPlaneAffineMinorant
          method.objective
          (method.iterate (φ K + 1))
          (method.subgradient (φ K + 1))
          xStar ≤
        tailSup :=
    fixedCut_le_tailSup_of_subsequence
      method
      hφ
      hxStar
      (Nat.succ_le_succ (Nat.zero_le (φ K)))
  linarith

/-- Helper for Chapter14 Theorem 14.4.2: if the iterate norms do not tend to `+∞`, then some
subsequence of the recorded iterates converges. -/
lemma existsAccumulationPoint_of_not_tendstoNormAtTop
    (method : EpigraphCuttingPlaneMethod n)
    (hNot :
      ¬ Tendsto (fun k : ℕ ↦ ‖method.iterate (k + 1)‖) atTop atTop) :
    ∃ xStar : Chapter14.Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) := by
  rw [Filter.tendsto_atTop_atTop] at hNot
  push Not at hNot
  rcases hNot with ⟨R, hR⟩
  have hFrequentlyBounded :
      ∃ᶠ k in atTop,
        method.iterate (k + 1) ∈ Metric.closedBall (0 : Chapter14.Point n) (max R 0) := by
    rw [Filter.frequently_atTop]
    intro N
    rcases hR N with ⟨k, hNk, hkR⟩
    refine ⟨k, hNk, ?_⟩
    -- A frequently bounded norm gives frequent membership in one closed Euclidean ball.
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact le_trans (le_of_lt hkR) (le_max_left _ _)
  -- Extract the convergent subsequence from the frequently bounded iterate set.
  rcases tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_closedBall (x := (0 : Chapter14.Point n)) (r := max R 0))
      hFrequentlyBounded with
    ⟨xStar, _hxStarClosure, φ, hφ, hxStar⟩
  refine ⟨xStar, φ, hφ, ?_⟩
  convert hxStar using 1
  funext k
  rfl

/-- Helper for Chapter14 Theorem 14.4.2: a strict gap between the tail supremum and the true
optimal value forces the iterate norms to diverge to `+∞`. -/
lemma tailGap_forces_normTendstoAtTop
    (method : EpigraphCuttingPlaneMethod n)
    (hBoundedBelow : BddBelow (method.objective '' method.feasibleSet))
    {tailSup : ℝ}
    (htailSup :
      tailSup = sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0))
    (hgap : tailSup < method.optimalValue) :
    Tendsto (fun k : ℕ ↦ ‖method.iterate (k + 1)‖) atTop atTop := by
  by_contra hNot
  rcases existsAccumulationPoint_of_not_tendstoNormAtTop method hNot with ⟨xStar, φ, hφ, hxStar⟩
  have hxStar_mem : xStar ∈ method.feasibleSet :=
    accumulationPoint_mem_feasibleSet method hxStar
  have hoptimal_le_obj :
      method.optimalValue ≤ method.objective xStar := by
    rw [method.optimalValue_eq_sInf_image]
    exact csInf_le hBoundedBelow ⟨xStar, hxStar_mem, rfl⟩
  have hobj_le_tailSup :
      method.objective xStar ≤ tailSup := by
    -- Route correction: the bounded branch closes directly from the accumulation-point objective
    -- estimate; no minimizer theorem is needed here.
    simpa [htailSup] using objective_le_tailSup_of_accumulationPoint method hφ hxStar
  exact (not_lt_of_ge (le_trans hoptimal_le_obj hobj_le_tailSup)) hgap


/-- Theorem 14.4.2 (1), with the non-escape condition needed on unbounded
polyhedra. It suffices that a subsequence stay bounded. The monotonicity and
existence of a limit below or equal to the optimum hold without this condition.
See the explicit unbounded run in checks/CuttingPlane.lean. -/
theorem lowerValue_tail_tendsto_optimalValue
    (method : EpigraphCuttingPlaneMethod n)
    (hBoundedBelow : BddBelow (method.objective '' method.feasibleSet))
    (hreturn : ¬ Tendsto (fun k : ℕ ↦ ‖method.iterate (k + 1)‖) atTop atTop) :
    Monotone (fun k : ℕ ↦ method.lowerValue (k + 2)) ∧
    Tendsto (fun k : ℕ ↦ method.lowerValue (k + 2)) atTop (nhds method.optimalValue) := by
  have he := le_antisymm (tailSup_le_optimalValue method)
    (not_lt.mp (fun hlt => hreturn (tailGap_forces_normTendstoAtTop method hBoundedBelow rfl hlt)))
  exact ⟨method.lowerValue_tail_monotone, he ▸ method.lowerValue_tail_tendsto_csSup⟩

/-- In particular the lower values converge to the optimum for bounded feasible
polyhedra. No upper bound on subgradients is required as input. -/
theorem lowerValue_tail_tendsto_optimalValue_of_bounded
    (method : EpigraphCuttingPlaneMethod n)
    (hS : Bornology.IsBounded method.feasibleSet) :
    Tendsto (fun k : ℕ ↦ method.lowerValue (k + 2)) atTop (nhds method.optimalValue) := by
  have hb : BddBelow (method.objective '' method.feasibleSet) := by
    refine ⟨method.lowerValue (1 + 1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact method.lowerValue_le_objective_of_mem_feasibleSet le_rfl hy
  refine (method.lowerValue_tail_tendsto_optimalValue hb ?_).2
  obtain ⟨C, hc⟩ := isBounded_iff_forall_norm_le.mp hS
  intro he
  obtain ⟨k, hk, hgt⟩ := ((eventually_ge_atTop 1).and (he.eventually (eventually_gt_atTop C))).exists
  exact (not_lt_of_ge (hc _ (method.iterate_succ_mem_feasibleSet hk))) hgt

/-- Chapter14 Theorem 14.4.2 (2): any accumulation point of the iterate sequence `{x_k}`,
represented by a convergent strictly monotone subsequence `k ↦ method.iterate (φ k + 1)`, is a
minimizer of `f` on the feasible set `S` for a source-faithful run generated by
Algorithm 14.4.1. -/
theorem accumulationPoint_isMinOn_feasibleSet
    (method : EpigraphCuttingPlaneMethod n)
    (hBoundedBelow : BddBelow (method.objective '' method.feasibleSet))
    {xStar : Chapter14.Point n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.feasibleSet ∧
      IsMinOn method.objective method.feasibleSet xStar := by
  refine ⟨accumulationPoint_mem_feasibleSet method hxStar, ?_⟩
  have hxStar_mem : xStar ∈ method.feasibleSet :=
    accumulationPoint_mem_feasibleSet method hxStar
  let tailSup : ℝ := sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0)
  have hobj_le_tailSup :
      method.objective xStar ≤ tailSup := by
    simpa [tailSup] using objective_le_tailSup_of_accumulationPoint method hφ hxStar
  have htailSup_le_optimal :
      tailSup ≤ method.optimalValue := by
    simpa [tailSup] using tailSup_le_optimalValue method
  have hoptimal_le_obj :
      method.optimalValue ≤ method.objective xStar := by
    rw [method.optimalValue_eq_sInf_image]
    exact csInf_le hBoundedBelow ⟨xStar, hxStar_mem, rfl⟩
  have hobjective_eq_optimal :
      method.objective xStar = method.optimalValue :=
    le_antisymm (le_trans hobj_le_tailSup htailSup_le_optimal) hoptimal_le_obj
  rw [isMinOn_iff]
  intro y hy
  have hoptimal_le_y :
      method.optimalValue ≤ method.objective y := by
    rw [method.optimalValue_eq_sInf_image]
    exact csInf_le hBoundedBelow ⟨y, hy, rfl⟩
  -- Once the accumulation point achieves the optimal value, every feasible objective dominates it.
  simpa [hobjective_eq_optimal] using hoptimal_le_y

#print axioms linearlyConstrainedPolyhedron
#print axioms subdifferentialAt
#print axioms cuttingPlaneAffineMinorant
#print axioms epigraphCuttingPlaneFeasibleSet
#print axioms EpigraphCuttingPlaneMethod.optimalValue

end EpigraphCuttingPlaneMethod

end
