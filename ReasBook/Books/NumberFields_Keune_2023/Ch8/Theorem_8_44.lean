/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Theorem 8.14 · Keune, *Number Fields* -/

@[expose] public section

open Filter
open scoped Topology

private theorem riemannZeta_regular_factor :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z = (z - 1)⁻¹ * g z := by
  classical
  let g := Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1
  refine ⟨g, ?_, by simp [g], ?_⟩
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h : z ≠ 1 := hz
      apply DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)))
      filter_upwards [eventually_ne_nhds h] with t ht
      exact Function.update_of_ne ht ..
    · simpa only [g, continuousAt_update_same] using riemannZeta_residue_one
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have h : z ≠ 1 := hz
    simp [g, Function.update_of_ne h, sub_ne_zero.mpr h]

private theorem riemannZeta_meromorphicAt_one : MeromorphicAt riemannZeta 1 := by
  obtain ⟨g, hg, _, heq⟩ := riemannZeta_regular_factor
  have h : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) 1 := analyticAt_id.sub analyticAt_const
  exact (h.meromorphicAt.inv.mul hg.meromorphicAt).congr (heq.mono fun _ hz ↦ hz.symm)

/-- On `1 < Re(s)`, the continuation agrees with the defining Dirichlet series. -/
theorem riemannZeta_agreesWith_dirichletSeries {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s := zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- The Riemann zeta function is meromorphic on the half-plane `0 < Re(s)`. -/
theorem riemannZeta_meromorphicOn_rightHalfPlane :
    MeromorphicOn riemannZeta {s : ℂ | 0 < s.re} := by
  intro s _
  by_cases h : s = 1
  · subst s
    exact riemannZeta_meromorphicAt_one
  · exact (analyticOn_riemannZeta s h).meromorphicAt

/-- On this half-plane it is analytic away from `s = 1`. -/
theorem riemannZeta_analyticAt_rightHalfPlane {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s h₁

/-- The meromorphic order at `s = 1` is `-1`, so the pole is simple. -/
theorem riemannZeta_simplePole_at_one :
    meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  obtain ⟨g, hg, hg1, heq⟩ := riemannZeta_regular_factor
  exact (meromorphicOrderAt_eq_int_iff riemannZeta_meromorphicAt_one).2
    ⟨g, hg, hg1.trans_ne one_ne_zero, by simpa using heq⟩

/-- The residue of the simple pole at `s = 1` is `1`. -/
theorem riemannZeta_residue_at_one :
    Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one
