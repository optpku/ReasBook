/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Topology.MetricSpace.Excess
public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.WeightedDerivative

import HigherDerivativeSendov_2026.Sendov.Classical.Conjecture

@[expose] public section

/-- A pointwise witness bounds the directed distance, including when the source is empty. -/
private theorem excess_le_of_witness {E F : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a ∈ E, ∃ z ∈ F, dist a z ≤ R) : Metric.excess E F ≤ R := by
  by_cases hE : E.Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz, hd⟩ := h a ha
    exact (Metric.infDist_le_dist_of_mem hz).trans hd
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simpa [Metric.excess] using hR

namespace Polynomial

private lemma iterate_natDegree (q : ℂ[X]) (k : ℕ) :
    (derivative^[k] q).natDegree = q.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', natDegree_derivative, ih]; omega

private lemma iterate_roots_in_disk {q : ℂ[X]}
    (hq : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (k : ℕ) (hk : k ≤ q.natDegree) :
    (derivative^[k] q).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 0 < (derivative^[k] q).degree := natDegree_pos_iff_degree_pos.mp (by
      rw [iterate_natDegree]; omega)
    exact (rootSet_derivative_subset_convexHull_rootSet hpos).trans
      (convexHull_min (ih (by omega)) (convex_closedBall (0 : ℂ) 1))

/-- **§2.1. Reduction of Theorem A.**
Every prescribed root of a complex polynomial of degree at least two whose zeros lie
in the closed unit disk has a root of its `s`-fold ordinary derivative within distance
`2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
theorem existsRootNearIterateDerivative (p : ℂ[X]) (s : ℕ)
    (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) (a : ℂ) (ha : p.IsRoot a) :
    ∃ ζ : ℂ, (derivative^[s] p).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) := by
  have hp := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have ha' : a ∈ p.rootSet ℂ := (mem_rootSet_of_ne hp).mpr ha
  by_cases hsone : s = 1
  · subst s
    obtain ⟨ζ, hζ, hd⟩ := Sendov.Classical.sendov hdegree rfl (fun w hw => by
      have hw' := hroots ((mem_rootSet_of_ne hp).mpr ((mem_roots hp).mp hw))
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw') ha
    exact ⟨ζ, by simpa using hζ, by simpa [norm_sub_rev, show (2 : ℝ)/(1+1) = 1 by norm_num] using hd⟩
  · obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr ha
    have hq : q ≠ 0 := by rintro rfl; simp_all
    have hdegreeq : p.natDegree = 1 + q.natDegree := by
      conv_lhs => rw [hpq, natDegree_mul (X_sub_C_ne_zero a) hq, natDegree_X_sub_C]
    have hqroots : q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro w hw
      apply hroots
      apply (mem_rootSet_of_ne hp).mpr
      have hw' := (mem_rootSet_of_ne hq).mp hw
      rw [coe_aeval_eq_eval, hpq, eval_mul]
      exact mul_eq_zero_of_right _ hw'
    let g := derivative^[s-1] q
    have hg : 0 < g.natDegree := by
      change 0 < (derivative^[s-1] q).natDegree
      rw [iterate_natDegree]; omega
    have hder : derivative^[s] q = g.derivative := by
      change derivative^[s] q = derivative (derivative^[s-1] q)
      conv_lhs => rw [← Nat.sub_add_cancel hs, Function.iterate_succ_apply']
    have hid : derivative^[s] p = (X-C a)*g.derivative + C (s : ℂ)*g := by
      rw [hpq, sub_mul, mul_comm X q, iterate_derivative_sub, iterate_derivative_mul_X,
        iterate_derivative_C_mul, hder, nsmul_eq_mul, C_eq_natCast]
      change g.derivative*X + (s : ℂ[X])*g - C a*g.derivative = _
      ring
    obtain ⟨ζ, hζ, hd⟩ := existsRootNearDerivativeCombination s g.natDegree g a
      (by omega) hg rfl (iterate_roots_in_disk hqroots _ (by omega))
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hroots ha')
    exact ⟨ζ, hid ▸ hζ, hd⟩

/-- **Theorem A.**
For a complex polynomial of degree at least two whose zeros lie in the closed unit
disk, the directed distance from its distinct zeros to those of its `s`-fold ordinary
derivative is at most `2 * s / (s + 1)`, for `1 ≤ s < p.natDegree`. -/
theorem rootExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  apply excess_le_of_witness (by positivity)
  intro a ha
  have hp := ne_zero_of_mem_rootSet ha
  obtain ⟨ζ, hζ, hd⟩ := existsRootNearIterateDerivative p s hdegree hroots hs hsdegree a
    ((mem_rootSet_of_ne hp).mp ha)
  have hder : derivative^[s] p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (derivative^[s] p).natDegree by rw [iterate_natDegree]; omega)
  exact ⟨ζ, (mem_rootSet_of_ne hder).mpr hζ, by simpa only [dist_eq_norm] using hd⟩

end Polynomial
