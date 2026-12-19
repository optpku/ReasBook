/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Adaptive
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_4

/-!
# Theorems 12.7.3–5 for the adaptive Powell–Yuan run

Discarding finitely many stages preserves the accumulation points and
the small-order test along any strictly increasing subsequence. The
proofs return statements at the indices of the original execution.
-/

noncomputable section

namespace AdaptivePowellYuan

open Filter Set Asymptotics

variable {n m : ℕ} {p : SmoothExactPenaltyMethod n m}
  {q : EqualityConstrainedProblem n m} {jump cutoff : ℝ} {z : Point n}

private theorem reindex {κ : ℕ → ℕ} (hk : StrictMono κ) (N : ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i, N + τ i = κ (i+N) := by
  refine ⟨fun i => κ (i+N) - N, ?_, fun i => Nat.add_sub_of_le ?_⟩
  · intro i j hij
    have h := hk (Nat.add_lt_add_right hij N)
    have hi : i+N ≤ κ (i+N) := hk.id_le (i+N)
    have hj : κ (i+N) < κ (j+N) := h
    dsimp
    omega
  · exact (Nat.le_add_left N i).trans (hk.id_le _)

/-- A cluster point arising from genuine stages. The definition excludes
an arbitrary sequence recorded after stopping. -/
def GeneratedCluster (p : SmoothExactPenaltyMethod n m) (z : Point n) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ i j, 1 ≤ j → j ≤ φ i → ¬p.terminatedAt j) ∧
    Tendsto (fun i => p.iterate (φ i + 1)) atTop (nhds z)

/-- Theorem 12.7.3 for the original, possibly changing penalty. -/
theorem cluster_isKKT (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 1 q.objective) (hc : ∀ i, ContDiff ℝ 1 (q.constraint i))
    (hz : GeneratedCluster p z) :
    ∃ lam : LagrangeNewtonMultiplier m, q.IsKKTPoint z lam := by
  obtain ⟨φ,hφ,ha,hz⟩ := hz
  have hall : InfiniteRun p := fun j hj => ha j j hj (hφ.id_le j)
  obtain ⟨u⟩ := shift_exists h.linked hr hall
  have hs := u.regular h
  obtain ⟨δ,hδ,hu⟩ := hs.curvature
  apply smoothExactPenalty_accumulationPoint_isKKTPoint q u.suffix hf hc
    hs.x hs.d hs.B hs.rank hδ hu
  obtain ⟨τ,ht,he⟩ := reindex hφ u.N
  refine ⟨τ,ht,fun _ j hj _ => u.live j hj,?_⟩
  have hv := (tendsto_add_atTop_iff_nat u.N).mpr hz
  simpa only [u.iterate, ← Nat.add_assoc, he] using hv

namespace Shift

theorem tends (u : Shift q p) (h : Tendsto p.sourceIterate atTop (nhds z)) :
    Tendsto u.suffix.sourceIterate atTop (nhds z) := by
  have he : u.suffix.sourceIterate = fun k => p.sourceIterate (k + u.N) :=
    funext fun k => by rw [u.x,Nat.add_comm]
  rw [he]
  exact (tendsto_add_atTop_iff_nat u.N).mpr h

end Shift

/-- Lemma 12.7.4 at the original subsequence, under the little-o
hypothesis (12.7.12). The smoothness assumption is for the Taylor
estimates in (12.7.16) and (12.7.17). -/
theorem full_along (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z)) {κ : ℕ → ℕ} (hk : StrictMono κ)
    (ht : (fun i => ‖p.sourceIterate (κ i) + p.sourceSearchDirection (κ i) - z‖) =o[atTop]
      (fun i => ‖p.sourceIterate (κ i) - z‖)) :
    ∀ᶠ i in atTop, p.sourceIterate (κ i + 1) =
      p.sourceIterate (κ i) + p.sourceSearchDirection (κ i) := by
  by_cases ha : InfiniteRun p
  · obtain ⟨u⟩ := shift_exists h.linked hr ha
    have hs := u.regular h
    obtain ⟨δ,hδ,hu⟩ := hs.curvature
    obtain ⟨τ,hτ,he⟩ := reindex hk u.N
    have hj : Tendsto (fun i : ℕ => i + u.N) atTop atTop :=
      (tendsto_add_atTop_iff_nat u.N).mpr tendsto_id
    have hv := eventually_fullStep_along_subsequence_of_trialPoint_isLittleO q
      u.suffix hs.x hs.d hs.B hs.rank hδ hu (u.tends hz) τ hτ hf hc (by
        simpa only [u.x,u.d,he,Function.comp_def] using ht.comp_tendsto hj)
    obtain ⟨i,hi⟩ := eventually_atTop.mp hv
    refine eventually_atTop.mpr ⟨i+u.N, fun j hj => ?_⟩
    have hstep := hi (j-u.N) (by omega)
    rw [u.x, u.x, u.d, ← Nat.add_assoc, he, Nat.sub_add_cancel (show u.N ≤ j by omega)] at hstep
    exact hstep
  obtain ⟨j,_,_,hfr⟩ := frozen ha
  filter_upwards [eventually_gt_atTop j] with i hi
  have hh := hi.trans_le (hk.id_le i)
  rw [(hfr _ (hh.trans (Nat.lt_succ_self _))).1,(hfr _ hh).1,(hfr _ hh).2.1,add_zero]

/-- Theorem 12.7.5, including the equality of the accepted update to
the full trial step. -/
theorem full_and_superlinear_of_zero (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z))
    (he : ∀ᶠ i in atTop, p.sourceIterate i = z →
      p.sourceIterate i + p.sourceSearchDirection i = z)
    (ht : HasSuperlinearlyConvergentStep p.sourceIterate p.sourceSearchDirection z) :
    (∀ᶠ i in atTop, p.sourceIterate (i+1) =
      p.sourceIterate i + p.sourceSearchDirection i) ∧
      HasQSuperlinearConvergenceTo p.sourceIterate z := by
  have hu := full_along h hr hf hc hz strictMono_id
    ((hasSuperlinearlyConvergentStep_iff_isLittleO _ _ _ he).mp ht)
  exact ⟨hu, ht.toHasQSuperlinearConvergenceTo hz hu⟩

end AdaptivePowellYuan
