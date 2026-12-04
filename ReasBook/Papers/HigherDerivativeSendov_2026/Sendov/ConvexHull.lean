/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.Sendov.Main
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

open Polynomial

/-- Corollary 1.3. Under the hypotheses of Theorem A, the directed distance from
the distinct zeros of `p` to the real convex hull of the distinct zeros of its
`s`-fold ordinary derivative is at most `2 * s / (s + 1)` for `1 ≤ s < p.natDegree`. -/
theorem rootConvexHullExcess_le (p : ℂ[X]) (s : ℕ) (hdegree : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1)
    (hs : 1 ≤ s) (hsdegree : s < p.natDegree) :
    Metric.excess (p.rootSet ℂ) (convexHull ℝ ((derivative^[s] p).rootSet ℂ)) ≤
      2 * (s : ℝ) / ((s : ℝ) + 1) := by
  let F := ((derivative^[s] p).rootSet ℂ)
  have hupper := Polynomial.rootExcess_le p s hdegree hroots hs hsdegree
  change Metric.excess (p.rootSet ℂ) F ≤ _ at hupper
  change Metric.excess (p.rootSet ℂ) (convexHull ℝ F) ≤ _
  rcases Set.eq_empty_or_nonempty F with hF | hF
  · simpa [hF] using hupper
  by_cases hE : (p.rootSet ℂ).Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨a, ha, rfl⟩
    exact (Metric.infDist_le_infDist_of_subset (subset_convexHull ℝ F) hF).trans
      ((le_csSup ((p.rootSet_finite ℂ).image _).bddAbove
        (Set.mem_image_of_mem (fun z => Metric.infDist z F) ha)).trans hupper)
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp [Metric.excess]
    positivity
