/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Basic

open scoped Gradient NewtonDecrement

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper for Theorem 5.3.11: an exact minimizer of the stopping-parameter penalty objective is
within `ν / t` of any closure comparison point, so the later GLB argument does not need an
attained optimizer. -/
private theorem centralPathPoint_objectiveGap_le_barrierParameter_div_of_mem_closure
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E) (t : Set.Ici (0 : ℝ)) (ht : 0 < (t : ℝ))
    (xOpt : closure dom)
    {xPath : dom}
    (hpath : IsMinOn (centralPathPenaltyObjective c F t) dom (xPath : E)) :
    inner ℝ c (xPath : E) - inner ℝ c (xOpt : E) ≤ (ν : ℝ) / (t : ℝ) := by
  let gap : ℝ := inner ℝ c (xPath : E) - inner ℝ c (xOpt : E)
  let scaledGap : ℝ := (t : ℝ) * gap
  -- Compare the penalty objective along the strict chord from `xPath` to the closure point.
  have hchord :
      ∀ α, α ∈ Set.Ico (0 : ℝ) 1 →
        α * scaledGap ≤ -(ν : ℝ) * Real.log (1 - α) := by
    intro α hα
    let z : E := (1 - α) • (xPath : E) + α • (xOpt : E)
    have hz_mem : z ∈ dom := strict_chord_mem_dom_of_mem_closure
      (hF := (inferInstance : IsSelfConcordantBarrierOnWith dom ν F)) xPath xOpt hα
    have hupper :
        F z ≤ F (xPath : E) - (ν : ℝ) * Real.log (1 - α) :=
      segment_upper_bound_log_one_sub_of_mem_closure
        (hF := (inferInstance : IsSelfConcordantBarrierOnWith dom ν F)) xPath xOpt hα
    have hmin :
        centralPathPenaltyObjective c F t (xPath : E) ≤ centralPathPenaltyObjective c F t z :=
      hpath hz_mem
    have hpair :
        inner ℝ c (xPath : E) - inner ℝ c z = α * gap := by
      dsimp [z, gap]
      calc
        inner ℝ c (xPath : E) - inner ℝ c ((1 - α) • (xPath : E) + α • (xOpt : E))
            = inner ℝ c (xPath : E) -
                ((1 - α) * inner ℝ c (xPath : E) + α * inner ℝ c (xOpt : E)) := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = α * (inner ℝ c (xPath : E) - inner ℝ c (xOpt : E)) := by ring
        _ = α * gap := by rfl
    have hpen :
        (t : ℝ) * (inner ℝ c (xPath : E) - inner ℝ c z) ≤ F z - F (xPath : E) := by
      rw [centralPathPenaltyObjective_apply, centralPathPenaltyObjective_apply] at hmin
      linarith
    have hchord' :
        α * scaledGap ≤ -(ν : ℝ) * Real.log (1 - α) := by
      have hpen' :
          (t : ℝ) * (α * gap) ≤ F z - F (xPath : E) := by
        rw [hpair] at hpen
        simpa [scaledGap, mul_assoc, mul_left_comm, mul_comm] using hpen
      linarith
    exact hchord'
  -- Reuse the Chapter 5.3.10 scalar chord argument verbatim after removing the unused optimizer
  -- witness from the interface.
  have hscaled : scaledGap ≤ (ν : ℝ) := by
    by_cases hν : ν = 0
    · have hhalf :
          (1 / 2 : ℝ) * scaledGap ≤ -(ν : ℝ) * Real.log (1 - (1 / 2 : ℝ)) := by
        exact hchord (1 / 2 : ℝ) (by constructor <;> norm_num)
      rw [hν] at hhalf
      norm_num at hhalf
      linarith
    · have hν_pos : 0 < (ν : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hν)
      by_contra hgap_gt
      have hε_pos : 0 < scaledGap / (ν : ℝ) - 1 := by
        have hgap_gt' : (ν : ℝ) < scaledGap := by
          exact not_le.mp hgap_gt
        have hdiv_lt : 1 < scaledGap / (ν : ℝ) := by
          exact (one_lt_div hν_pos).2 hgap_gt'
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε_pos
      have hα_mem : (1 / ((n : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) 1 := by
        constructor
        · positivity
        · have htwo_pos : 0 < (n : ℝ) + 2 := by positivity
          exact (div_lt_one htwo_pos).2 (by linarith)
      have hstep :
          (1 / ((n : ℝ) + 2)) * scaledGap ≤
            -(ν : ℝ) * Real.log (1 - 1 / ((n : ℝ) + 2)) := by
        exact hchord (1 / ((n : ℝ) + 2)) hα_mem
      have hlog_bound :
          -(Real.log (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) ≤
            1 + 1 / ((n : ℝ) + 1) := by
        have hratio_pos : 0 < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
        have hratio_bound :
            Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
          have hlog := Real.log_le_sub_one_of_pos hratio_pos
          have hden1_pos : 0 < (n : ℝ) + 1 := by positivity
          have hsplit :
              ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
            field_simp [hden1_pos.ne']
            ring
          have hrewrite :
              ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
            rw [hsplit]
            ring
          simpa [hrewrite] using hlog
        have hden1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hden2 : (n : ℝ) + 2 ≠ 0 := by positivity
        have hratio_eq :
            -(Real.log (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2)) =
              ((n : ℝ) + 2) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
          have hbase_eq :
              (1 - 1 / ((n : ℝ) + 2) : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
            field_simp [hden2]
            ring
          have hinv_eq :
              ((1 - 1 / ((n : ℝ) + 2)) : ℝ)⁻¹ = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
            rw [hbase_eq]
            field_simp [hden1, hden2]
          have hlog_inv :
              -Real.log (1 - 1 / ((n : ℝ) + 2)) =
                Real.log (((1 - 1 / ((n : ℝ) + 2)) : ℝ)⁻¹) := by
            exact (Real.log_inv (1 - 1 / ((n : ℝ) + 2))).symm
          calc
            -(Real.log (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))
                = -(((n : ℝ) + 2) * Real.log (1 - 1 / ((n : ℝ) + 2))) := by
                    field_simp [hden2]
            _ = ((n : ℝ) + 2) * (-Real.log (1 - 1 / ((n : ℝ) + 2))) := by
                  ring
            _ = ((n : ℝ) + 2) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
                  rw [hlog_inv, hinv_eq]
        calc
          -(Real.log (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))
              = ((n : ℝ) + 2) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := hratio_eq
          _ ≤ ((n : ℝ) + 2) * (1 / ((n : ℝ) + 1)) := by
                exact mul_le_mul_of_nonneg_left hratio_bound (by positivity)
          _ = 1 + 1 / ((n : ℝ) + 1) := by
                field_simp [hden1]
                ring
      have hgap_bound :
          scaledGap ≤ (ν : ℝ) * (1 + 1 / ((n : ℝ) + 1)) := by
        have hα_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hdiv_bound :
            scaledGap ≤
              (-(ν : ℝ) * Real.log (1 - 1 / ((n : ℝ) + 2))) /
                (1 / ((n : ℝ) + 2)) := by
          refine (le_div_iff₀ hα_pos).2 ?_
          simpa [mul_assoc, mul_left_comm, mul_comm] using hstep
        have hrhs_nonneg : 0 ≤ (ν : ℝ) := by
          exact_mod_cast ν.2
        calc
          scaledGap ≤
              (-(ν : ℝ) * Real.log (1 - 1 / ((n : ℝ) + 2))) /
                (1 / ((n : ℝ) + 2)) := hdiv_bound
          _ = (ν : ℝ) *
              (-(Real.log (1 - 1 / ((n : ℝ) + 2))) / (1 / ((n : ℝ) + 2))) := by
                field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
          _ ≤ (ν : ℝ) * (1 + 1 / ((n : ℝ) + 1)) := by
                exact mul_le_mul_of_nonneg_left hlog_bound hrhs_nonneg
      have hsmall :
          1 + 1 / ((n : ℝ) + 1) < scaledGap / (ν : ℝ) := by
        have := hn
        linarith
      have hlarge :
          (ν : ℝ) * (1 + 1 / ((n : ℝ) + 1)) < scaledGap := by
        simpa [mul_comm] using (lt_div_iff₀ hν_pos).1 hsmall
      exact (not_lt_of_ge hgap_bound) hlarge
  -- Divide the scaled gap bound by the positive stopping parameter.
  exact (le_div_iff₀ ht).2 (by simpa [gap, scaledGap, mul_comm] using hscaled)

/-- Helper for Theorem 5.3.11: the approximate-centering objective-gap estimate at the stopping
parameter only needs an arbitrary closure comparison point once the exact penalty minimizer is
available. -/
private theorem
    centralPathApproximateCenter_objectiveGap_le_barrierParameter_add_error_div_of_mem_closure
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E) (t : Set.Ici (0 : ℝ)) {β : ℝ} (ht : 0 < (t : ℝ)) (hβ : β < 1)
    (xOpt : closure dom)
    {xPath x : dom}
    (hpath : IsMinOn (centralPathPenaltyObjective c F t) dom (xPath : E))
    (hxH : (fderiv ℝ (∇ F) (x : E)).det ≠ 0)
    (happrox :
      HessianDualLocalNorm.ofDetNeZero F (x : E)
        (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2) hxH
        ((InnerProductSpace.toDual ℝ E) ((t : ℝ) • c + ∇ F (x : E))) ≤ β) :
    inner ℝ c (x : E) - inner ℝ c (xOpt : E) ≤
      ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) / (t : ℝ) := by
  -- Route correction: use the corrected exact-gap companion theorem instead of threading an
  -- unnecessary optimizer witness through the stopping proof.
  have hcorr :
      inner ℝ c (x : E) - inner ℝ c (xPath : E) ≤
        ((β + Real.sqrt (ν : ℝ)) / (t : ℝ)) * (β / (1 - β)) :=
    centralPathPenalty_objectiveCorrection_le_error_div
      (dom := dom) (ν := ν) (F := F) c t ht hβ hpath hxH happrox
  have hgap :
      inner ℝ c (xPath : E) - inner ℝ c (xOpt : E) ≤ (ν : ℝ) / (t : ℝ) :=
    centralPathPoint_objectiveGap_le_barrierParameter_div_of_mem_closure
      (dom := dom) (ν := ν) (F := F) c t ht xOpt hpath
  have hsplit :
      inner ℝ c (x : E) - inner ℝ c (xOpt : E) =
        (inner ℝ c (x : E) - inner ℝ c (xPath : E)) +
          (inner ℝ c (xPath : E) - inner ℝ c (xOpt : E)) := by
    ring
  -- Add the approximate-center correction to the exact central-path gap and normalize the
  -- resulting scalar expression.
  calc
    inner ℝ c (x : E) - inner ℝ c (xOpt : E) =
        (inner ℝ c (x : E) - inner ℝ c (xPath : E)) +
          (inner ℝ c (xPath : E) - inner ℝ c (xOpt : E)) := hsplit
    _ ≤ ((β + Real.sqrt (ν : ℝ)) / (t : ℝ)) * (β / (1 - β)) + (ν : ℝ) / (t : ℝ) := by
          exact add_le_add hcorr hgap
    _ = ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) / (t : ℝ) := by
          field_simp [ht.ne', sub_ne_zero.mpr (ne_of_lt hβ)]
          ring

/-- Helper for Theorem 5.3.11: any closure comparison point gives the same `ε`-accuracy estimate
once the stopping threshold, the exact penalty minimizer at the stopping parameter, and the
terminal approximate-centering hypotheses are available. -/
theorem pathFollowing_objectiveGap_le_epsilon_of_closurePoint
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (xOpt : closure dom)
    {β ε : ℝ}
    (t : ℕ → ℝ)
    (x : ℕ → E)
    (mem_domain : ∀ k : ℕ, x k ∈ dom)
    (hessian_nondegenerate : ∀ k : ℕ, (fderiv ℝ (∇ F) (x k)).det ≠ 0)
    (stopIndex : ℕ)
    (epsilon_pos : 0 < ε)
    (beta_nonneg : 0 ≤ β)
    (beta_lt_half : β < 1 / 2)
    (tStop : Set.Ici (0 : ℝ))
    (htStop : (tStop : ℝ) = t stopIndex)
    (htStop_pos : 0 < (tStop : ℝ))
    (xPath : dom)
    (hpath : IsMinOn (centralPathPenaltyObjective c F tStop) dom (xPath : E))
    (hstop : barrierPathFollowingStoppingThreshold ν β ε ≤ t stopIndex)
    (happrox_stop :
      HessianDualLocalNorm.ofDetNeZero F (x stopIndex)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 (mem_domain stopIndex))
          (hessian_nondegenerate stopIndex)
          ((InnerProductSpace.toDual ℝ E)
            (t stopIndex • c + ∇ F (x stopIndex))) ≤
        β) :
    inner ℝ c (x stopIndex) - inner ℝ c (xOpt : E) ≤ ε :=
  by
  let xStop : dom := ⟨x stopIndex, mem_domain stopIndex⟩
  have hbeta_lt_one : β < 1 := by
    linarith
  have happrox_stop' :
      HessianDualLocalNorm.ofDetNeZero F (xStop : E)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStop.2)
          (hessian_nondegenerate stopIndex)
          ((InnerProductSpace.toDual ℝ E)
            ((tStop : ℝ) • c + ∇ F (xStop : E))) ≤
        β := by
    rw [htStop]
    exact happrox_stop
  -- Route correction: use the closure-point companion of Theorem 5.3.10 instead of the earlier
  -- over-strong optimizer-witness interface.
  have hgap :
      inner ℝ c (x stopIndex) - inner ℝ c (xOpt : E) ≤
        ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) / (tStop : ℝ) := by
    simpa [xStop] using
      (centralPathApproximateCenter_objectiveGap_le_barrierParameter_add_error_div_of_mem_closure
        (dom := dom) (ν := ν) (F := F) c tStop (β := β)
        htStop_pos hbeta_lt_one xOpt
        (xPath := xPath) (x := xStop) hpath
        (hessian_nondegenerate stopIndex) happrox_stop')
  have hthreshold_le :
      ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) / ε ≤ (tStop : ℝ) := by
    rw [htStop]
    exact hstop
  have hscaled :
      ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) ≤ (tStop : ℝ) * ε := by
    exact (div_le_iff₀ epsilon_pos).1 hthreshold_le
  have hbound :
      ((ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β)) / (tStop : ℝ) ≤ ε := by
    exact (div_le_iff₀ htStop_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled)
  -- The stopping threshold converts the Chapter 5.3.10 bound into the target `ε`-estimate.
  exact le_trans hgap hbound

/-- Auxiliary witness-based objective-gap estimate for the Chapter 5 path-following stopping
theorem: if `xOpt` attains the optimal value over `closure dom`, then the terminal iterate has
objective gap at most `ε` relative to that optimizer once an exact penalty minimizer at the
stopping parameter is supplied. This is the proof-oriented bridge to the source-facing
optimal-value formulation. -/
theorem pathFollowing_objectiveGap_le_epsilon_of_optimalPoint
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (xOpt : closure dom)
    (hopt : ∀ y : closure dom, inner ℝ c (xOpt : E) ≤ inner ℝ c (y : E))
    {β ε : ℝ}
    (t : ℕ → ℝ)
    (x : ℕ → E)
    (mem_domain : ∀ k : ℕ, x k ∈ dom)
    (hessian_nondegenerate : ∀ k : ℕ, (fderiv ℝ (∇ F) (x k)).det ≠ 0)
    (stopIndex : ℕ)
    (epsilon_pos : 0 < ε)
    (beta_nonneg : 0 ≤ β)
    (beta_lt_half : β < 1 / 2)
    (tStop : Set.Ici (0 : ℝ))
    (htStop : (tStop : ℝ) = t stopIndex)
    (htStop_pos : 0 < (tStop : ℝ))
    (xPath : dom)
    (hpath : IsMinOn (centralPathPenaltyObjective c F tStop) dom (xPath : E))
    (hstop : barrierPathFollowingStoppingThreshold ν β ε ≤ t stopIndex)
    (happrox_stop :
      HessianDualLocalNorm.ofDetNeZero F (x stopIndex)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 (mem_domain stopIndex))
          (hessian_nondegenerate stopIndex)
          ((InnerProductSpace.toDual ℝ E)
            (t stopIndex • c + ∇ F (x stopIndex))) ≤
        β) :
    inner ℝ c (x stopIndex) - inner ℝ c (xOpt : E) ≤ ε :=
  let _ := hopt
  pathFollowing_objectiveGap_le_epsilon_of_closurePoint
    c xOpt
    t x mem_domain hessian_nondegenerate stopIndex
    epsilon_pos beta_nonneg beta_lt_half
    tStop htStop htStop_pos xPath hpath hstop happrox_stop

/-- The terminal objective-gap half of the Chapter 5 path-following stopping theorem, extracted as
a named companion lemma for the threshold-crossing iterate once the terminal approximate-centering
bound is available, stated against the optimal value `c*` over `closure dom`, and requiring the
same exact stopping-parameter minimizer used in the proof-oriented companion above. -/
theorem pathFollowing_objectiveGap_le_epsilon
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (cStar : ℝ)
    (hcStar : IsBarrierPathFollowingOptimalValue c dom cStar)
    {β ε : ℝ}
    (t : ℕ → ℝ)
    (x : ℕ → E)
    (mem_domain : ∀ k : ℕ, x k ∈ dom)
    (hessian_nondegenerate : ∀ k : ℕ, (fderiv ℝ (∇ F) (x k)).det ≠ 0)
    (stopIndex : ℕ)
    (epsilon_pos : 0 < ε)
    (beta_nonneg : 0 ≤ β)
    (beta_lt_half : β < 1 / 2)
    (tStop : Set.Ici (0 : ℝ))
    (htStop : (tStop : ℝ) = t stopIndex)
    (htStop_pos : 0 < (tStop : ℝ))
    (xPath : dom)
    (hpath : IsMinOn (centralPathPenaltyObjective c F tStop) dom (xPath : E))
    (hstop : barrierPathFollowingStoppingThreshold ν β ε ≤ t stopIndex)
    (happrox_stop :
      HessianDualLocalNorm.ofDetNeZero F (x stopIndex)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 (mem_domain stopIndex))
          (hessian_nondegenerate stopIndex)
          ((InnerProductSpace.toDual ℝ E)
            (t stopIndex • c + ∇ F (x stopIndex))) ≤
        β) :
    inner ℝ c (x stopIndex) - cStar ≤ ε :=
  by
  have hlower :
      ∀ z : closure dom, inner ℝ c (x stopIndex) - ε ≤ inner ℝ c (z : E) := by
    intro z
    -- Every closure comparison point satisfies the same `ε`-estimate, so `⟪c, x_N⟫ - ε` is a
    -- lower bound for the whole closure objective image.
    have hz :
        inner ℝ c (x stopIndex) - inner ℝ c (z : E) ≤ ε :=
      pathFollowing_objectiveGap_le_epsilon_of_closurePoint
        (dom := dom) (ν := ν) (F := F)
        c z t x mem_domain hessian_nondegenerate stopIndex
        epsilon_pos beta_nonneg beta_lt_half
        tStop htStop htStop_pos xPath hpath hstop happrox_stop
    linarith
  have hlower_set :
      ∀ y ∈ ((fun z : E ↦ inner ℝ c z) '' closure dom),
        inner ℝ c (x stopIndex) - ε ≤ y := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hlower ⟨z, hz⟩
  have hglb :
      inner ℝ c (x stopIndex) - ε ≤ cStar :=
    hcStar.2 hlower_set
  linarith

end
