/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Recovery

open Filter Topology
namespace BFGS.Sextic

/-- Two analytic inverse branches on a common box. InverseData.pair gives
the exact two steps and estimates. Branches.lip includes the quotient t/z. -/
theorem lemma8 :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ B : InverseData ε,
      (∀ b, ∀ y ∈ rect, B.f b (0, y) = (0, root b y.1, 1)) ∧
      (∀ b x, Box ε x → AnalyticAt ℝ (B.f b) x) := by
  obtain ⟨D⟩ := Poly.coefficients
  exact lemma8_of_coefficients D

theorem local_branches : LocalBranches := by
  obtain ⟨D⟩ := Poly.coefficients
  exact local_of_coefficients D

end BFGS.Sextic
