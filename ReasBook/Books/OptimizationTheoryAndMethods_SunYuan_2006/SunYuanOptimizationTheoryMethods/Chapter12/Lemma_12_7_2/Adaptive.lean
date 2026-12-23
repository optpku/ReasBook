/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2
import ReasLib.Optimization.Algorithms.SQP.PowellYuan.Penalty

/-!
# Lemma 12.7.2 with an adaptive penalty

The algorithm on pp. 551–552 does not specify how to choose between
several admissible penalties. We give a sufficient rule allowing changes
both between stages and within the line search. Only the resulting tail
is passed to the fixed-penalty convergence argument.
-/

noncomputable section

namespace AdaptivePowellYuan

open Filter Set

variable {n m : ℕ} {p : SmoothExactPenaltyMethod n m}
  {q : EqualityConstrainedProblem n m} {jump cutoff : ℝ}

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Boundedness, full column rank and (12.7.9) for the original run. -/
structure Regular (q : EqualityConstrainedProblem n m) (p : SmoothExactPenaltyMethod n m) : Prop where
  linked : IsSmoothExactPenaltyMethodFor q p
  x : Bornology.IsBounded (range p.sourceIterate)
  d : Bornology.IsBounded (range p.sourceSearchDirection)
  B : Bornology.IsBounded (range p.sourceHessianOperator)
  rank : ∀ y, Function.Injective (Matrix.toEuclideanLin (q.constraintGradientMatrix y))
  curvature : ∃ δ : ℝ, 0 < δ ∧ ∀ k, 1 ≤ k → ∀ v,
    (Matrix.toEuclideanLin (q.constraintGradientMatrix (p.sourceIterate k))).adjoint v = 0 →
      δ * ‖v‖^2 ≤ inner ℝ v (p.sourceHessianOperator k v)

/-- All positive stages are executed, with no termination. -/
def InfiniteRun (p : SmoothExactPenaltyMethod n m) :=
  ∀ j : ℕ, 1 ≤ j → ¬ p.terminatedAt j

theorem InfiniteRun.through (h : InfiniteRun p) (k : ℕ) :
    ¬ ∃ j, 1 ≤ j ∧ j ≤ k ∧ p.terminatedAt j := by
  rintro ⟨j,hj,_,hf⟩
  exact h j hj hf

theorem tail_linked (h : IsSmoothExactPenaltyMethodFor q p)
    (N : ℕ) (hp : 0 < p.sigmaStart (N+1)) :
    IsSmoothExactPenaltyMethodFor q (p.tail N hp) := by
  obtain ⟨P,hP,hobj,hval,htrial,hs,hJ⟩ := h
  exact ⟨P,hP,fun k => hobj (N+k),fun k => hval (N+k),fun k => htrial (N+k),
    fun k => hs (N+k),hJ⟩

/-- The shifted fixed-penalty run and its index in the original trace. -/
structure Shift (q : EqualityConstrainedProblem n m) (p : SmoothExactPenaltyMethod n m) where
  N : ℕ
  positive : 0 < p.sigmaStart (N+1)
  suffix : SmoothExactPenaltyMethodRunFor q
  suffix_eq : suffix.toSmoothExactPenaltyMethod = p.tail N positive
  active : InfiniteRun p
  stable : ∀ k, N+1 ≤ k → p.sigmaStart k = p.sigmaStart (N+1) ∧
      ∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k

theorem shift_exists (hl : IsSmoothExactPenaltyMethodFor q p)
    (hr : p.PenaltyPolicy jump cutoff) (ha : InfiniteRun p) :
    Nonempty (Shift q p) := by
  obtain ⟨N,hp,h⟩ := p.penalty_tail hr ha
  have hs (k : ℕ) (hk : 1 ≤ k) := (h (N+k) (by omega)).2
  let y : SmoothExactPenaltyMethodRunFor q := {
    toSmoothExactPenaltyMethod := p.tail N hp
    isFor := tail_linked hl N hp
    sigma_eq_sigmaStart_of_live := fun k hk _ => hs k hk
    sigma_pos_of_live := fun k hk _ =>
      hr.positive (N+k) ⟨by omega,fun i hi _ => ha i hi⟩
    sigma_zero_eq_sigmaStart := fun k hk _ => hs k hk 0 (Nat.zero_le _)
  }
  exact ⟨⟨N,hp,y,rfl,ha,h⟩⟩

namespace Shift

variable (u : Shift q p)

theorem live : InfiniteRun u.suffix.toSmoothExactPenaltyMethod := by
  rw [u.suffix_eq]
  exact fun i hi => u.active (u.N+i) (by omega)

theorem iterate (k : ℕ) : u.suffix.iterate k = p.iterate (u.N+k) := by
  rw [u.suffix_eq]
  rfl

theorem x (k : ℕ) : u.suffix.sourceIterate k = p.sourceIterate (u.N+k) := by
  rw [u.suffix.sourceIterate_eq_iterate_of_no_terminatedAt (u.live.through k),
    p.sourceIterate_eq_iterate_of_no_terminatedAt (u.active.through _), u.iterate]

theorem d (k : ℕ) : u.suffix.sourceSearchDirection k = p.sourceSearchDirection (u.N+k) := by
  rw [u.suffix.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt (u.live.through k),
    p.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt (u.active.through _), u.suffix_eq]
  rfl

theorem B (k : ℕ) : u.suffix.sourceHessianOperator k = p.sourceHessianOperator (u.N+k) := by
  rw [u.suffix.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (u.live.through k),
    p.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (u.active.through _), u.suffix_eq]
  rfl

theorem regular (h : Regular q p) : Regular q u.suffix.toSmoothExactPenaltyMethod := by
  refine ⟨u.suffix.isFor, h.x.subset ?_, h.d.subset ?_, h.B.subset ?_, h.rank, ?_⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨u.N+k,(u.x k).symm⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨u.N+k,(u.d k).symm⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨u.N+k,(u.B k).symm⟩
  · obtain ⟨δ,hδ,hq⟩ := h.curvature
    refine ⟨δ,hδ,fun k hk v => ?_⟩
    rw [u.x, u.B]
    exact hq (u.N+k) (by omega) v


theorem source_stable :
    ∀ k, u.N+1 ≤ k → ∀ i, i ≤ p.acceptedInnerIndex k →
      sourcePenaltyParameter p k i = p.sigmaStart (u.N+1) := by
  intro k hk i hi
  rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt p (by omega) (u.active.through k)]
  exact ((u.stable k hk).2 i hi).trans (u.stable k hk).1

include u in
theorem decay (h : Regular q p) (hf : ContDiff ℝ 1 q.objective)
    (hc : ∀ i, ContDiff ℝ 1 (q.constraint i)) :
    Tendsto (fun k => ‖p.sourceSearchDirection k‖) atTop (nhds 0) := by
  have hs := u.regular h
  obtain ⟨δ,hδ,hq⟩ := hs.curvature
  obtain ⟨_,_,_,hd⟩ := SmoothExactPenaltyMethod.penaltyAndDirectionDecay_of_bounded q
    u.suffix hf hc hs.x hs.d hs.B hs.rank hδ hq
  apply (tendsto_add_atTop_iff_nat u.N).mp
  simpa only [u.d, Nat.add_comm u.N] using hd

end Shift

/-- At a stopping event all later source variables use the frozen
iterate and the zero direction, independently of the recorded values
outside the execution. -/
theorem frozen (hs : ¬ InfiniteRun p) :
    ∃ j, 1 ≤ j ∧ (∀ i, 1 ≤ i → i < j → ¬ p.terminatedAt i) ∧
      ∀ k, j < k → p.sourceIterate k = p.iterate j ∧ p.sourceSearchDirection k = 0 ∧
        ∀ i, sourcePenaltyParameter p k i = p.sigmaStart j := by
  classical
  unfold InfiniteRun at hs
  push Not at hs
  let j := Nat.find hs
  obtain ⟨hj,ht⟩ := Nat.find_spec hs
  change 1 ≤ j at hj
  refine ⟨j,hj,fun i hi hlt h => Nat.find_min hs hlt ⟨hi,h⟩,?_⟩
  intro k hk
  have hp : ∃ i, 1 ≤ i ∧ i < k ∧ p.terminatedAt i := ⟨j,hj,hk,ht⟩
  have he : Nat.find hp = j := by
    obtain ⟨hi,_,hh⟩ := Nat.find_spec hp
    exact Nat.le_antisymm (Nat.find_min' hp ⟨hj,hk,ht⟩) (Nat.find_min' hs ⟨hi,hh⟩)
  simp [SmoothExactPenaltyMethod.sourceIterate,SmoothExactPenaltyMethod.sourceSearchDirection,
    sourcePenaltyParameter,hp,he]

/-- Penalty stabilization including every executed inner trial, and not
only the accepted values. -/
def AllTrialsStable (p : SmoothExactPenaltyMethod n m) (K : ℕ) : Prop :=
  PenaltyParameterStabilizesAt p K ∧ ∀ k, K ≤ k → ∀ i, i ≤ p.acceptedInnerIndex k →
    sourcePenaltyParameter p k i = sourcePenaltyParameter p K 0

theorem penalty_stabilizes (hr : p.PenaltyPolicy jump cutoff) :
    ∃ K, 1 ≤ K ∧ AllTrialsStable p K := by
  by_cases ha : InfiniteRun p
  · obtain ⟨N,hp,h⟩ := p.penalty_tail hr ha
    have he (k : ℕ) (hk : N+1 ≤ k) (i : ℕ) (hi : i ≤ p.acceptedInnerIndex k) :
        sourcePenaltyParameter p k i = p.sigmaStart (N+1) := by
      rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt p (by omega) (ha.through k)]
      exact ((h k hk).2 i hi).trans (h k hk).1
    have h0 := he (N+1) le_rfl 0 (Nat.zero_le _)
    refine ⟨N+1, by omega, ⟨by rwa [h0],?_⟩, fun k hk i hi => (he k hk i hi).trans h0.symm⟩
    intro k hk i hi
    have hh : ¬ ∃ j, 1 ≤ j ∧ j < k ∧ p.terminatedAt j := by
      rintro ⟨j,hj,_,ht⟩
      exact ha j hj ht
    have heq : i = p.acceptedInnerIndex k := by
      simpa [IsSourcePenaltyParameterIndex,hh,ha k (by omega)] using hi
    exact (he k hk i heq.le).trans h0.symm
  · obtain ⟨j,hj,hn,hf⟩ := frozen ha
    have hp := p.start_pos_before_stop hr hj hn
    have he (k : ℕ) (hk : j+1 ≤ k) := (hf k hk).2.2
    have h0 := he (j+1) le_rfl 0
    exact ⟨j+1, by omega, ⟨by rwa [h0],fun k hk i _ => (he k hk i).trans h0.symm⟩,
      fun k hk i _ => (he k hk i).trans h0.symm⟩

/-- Lemma 12.7.2, with a genuinely adaptive penalty and a convergence
statement for the whole sequence from the original initial point. -/
theorem penalty_and_direction (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 1 q.objective) (hc : ∀ i, ContDiff ℝ 1 (q.constraint i)) :
    (∃ K, 1 ≤ K ∧ AllTrialsStable p K) ∧
      Tendsto (fun k => ‖p.sourceSearchDirection k‖) atTop (nhds 0) := by
  refine ⟨penalty_stabilizes hr,?_⟩
  by_cases ha : InfiniteRun p
  · obtain ⟨u⟩ := shift_exists h.linked hr ha
    exact u.decay h hf hc
  obtain ⟨j,_,_,hfr⟩ := frozen ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop j] with k hk
  simp [(hfr k hk).2.1]

end AdaptivePowellYuan
