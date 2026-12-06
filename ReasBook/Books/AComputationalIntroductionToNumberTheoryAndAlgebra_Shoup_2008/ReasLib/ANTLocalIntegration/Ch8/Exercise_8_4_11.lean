/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_11_Polynomial
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Exercise 8.4.11: pointwise error of Bernstein approximations

Let `f : [0,1] → ℝ` satisfy `|f(s) - f(t)| ≤ c |s - t|`. For
`B_{n,f}(T) = ∑ k, binom(n,k) f(k/n) T^k (1-T)^(n-k)`, the source proves
`|B_{n,f}(p) - f(p)| ≤ c / (2 √n)` for every positive integer `n` and every `p ∈ [0,1]`.

The concrete polynomial `B_{n,f}` and its evaluation API live in
`Ch8.Exercise_8_4_11_Polynomial`; this file records the source's pointwise estimate.
-/

open Polynomial unitInterval

@[expose] public section

noncomputable section

namespace Bernstein

/-- Exercise 8.4.11. Let `f : [0,1] → ℝ` be Lipschitz with constant `c`, so that
`|f(s) - f(t)| ≤ c |s - t|` for all `s, t ∈ [0,1]`. For every positive integer `n` and every
`p ∈ [0,1]`,
`|B_{n,f}(p) - f(p)| ≤ c / (2 * Real.sqrt n)`, where `B_{n,f}(p)` is the evaluation of
`bernsteinPolynomialOnUnitInterval f n` at `p`. -/
theorem bernstein_error_le_of_lipschitz {f : I → ℝ} {c : NNReal} (hf : LipschitzWith c f)
    {n : ℕ} (hn : 0 < n) (x : I) :
    |eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) - f x| ≤
      (c : ℝ) / (2 * Real.sqrt n) :=
  sorry

/-- Mathlib's `lipschitzWith_iff_dist_le_mul`, specialized to `f : [0,1] → ℝ`: the condition
`LipschitzWith c f` is equivalent to the metric bound
`dist (f s) (f t) ≤ c * dist s t` for all `s, t ∈ [0,1]`. -/
theorem lipschitzWith_iff_dist_le_mul_unitInterval {f : I → ℝ} {c : NNReal} :
    LipschitzWith c f ↔ ∀ s t : I, dist (f s) (f t) ≤ (c : ℝ) * dist s t :=
  sorry

/-- Source-style form of the Bernstein error estimate, with the Lipschitz hypothesis written
literally as the book's `|f(s) - f(t)| ≤ c |s - t|` for all `s, t ∈ [0,1]`. -/
theorem bernstein_error_le_of_abs_sub_le {f : I → ℝ} {c : NNReal}
    (hf : ∀ s t : I, |((f s : ℝ) - (f t : ℝ))| ≤ (c : ℝ) * |((s : ℝ) - (t : ℝ))|)
    {n : ℕ} (hn : 0 < n) (x : I) :
    |eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) - f x| ≤
      (c : ℝ) / (2 * Real.sqrt n) :=
  sorry

/-- Metric-distance form of the Bernstein error estimate, with the Lipschitz hypothesis
`|f(s) - f(t)| ≤ c * dist s t` for all `s, t ∈ [0,1]`. -/
theorem bernstein_error_le_of_abs_sub_le_dist {f : I → ℝ} {c : NNReal}
    (hf : ∀ s t : I, |((f s : ℝ) - f t)| ≤ (c : ℝ) * dist s t) {n : ℕ} (hn : 0 < n)
    (x : I) :
    |eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) - f x| ≤
      (c : ℝ) / (2 * Real.sqrt n) :=
  sorry

/-- A grid point `k/n` with `0 ≤ k ≤ n`. -/
def bernsteinGridPoint (n : ℕ) (hn : 0 < n) (k : Fin (n + 1)) : I :=
  ⟨(k.val : ℝ) / (n : ℝ), by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkR : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact ⟨div_nonneg (by positivity) hnR.le, (div_le_one hnR).2 hkR⟩⟩

/-- Evaluating the Bernstein polynomial equals the expectation of `f(X/n)` for the actual
binomial law of the number of successes `X`. -/
theorem bernstein_eval_eq_binomial_expectation (f : I → ℝ) {n : ℕ} (hn : 0 < n) (x : I) :
    eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) =
      ∫ k : ℕ, (if hk : k ≤ n then f (bernsteinGridPoint n hn ⟨k, Nat.lt_succ_of_le hk⟩)
        else 0) ∂(ProbabilityTheory.binomial n x) := by sorry

/-- The error bound gives arbitrary uniform accuracy at sufficiently large degrees. -/
theorem bernstein_approximation_uniform {f : I → ℝ} {c : NNReal} (hf : LipschitzWith c f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x : I,
      |eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) - f x| < ε := by sorry

end Bernstein
