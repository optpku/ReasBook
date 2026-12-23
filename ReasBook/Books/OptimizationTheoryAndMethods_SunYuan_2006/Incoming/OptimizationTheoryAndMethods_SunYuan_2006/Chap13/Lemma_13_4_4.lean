/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import ReasLib.Analysis.Series.SplitDecay

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Lemma_13_4_4.lean
Chapter13 Lemma 13.4.4. The shifted indices `k + 1 ∈ I` encode the 1-based
exceptional subseries. Positivity of `Δ` follows from the reciprocal lower bound.
The proof uses `β₄` as a uniform bound when `β₁ ≤ β₄` and obtains positivity
of `β₁` from `β₄ < β₁` in the other branch.
-/
#check (_root_.ReasLib.SplitDecay.summable_reciprocals :
    ∀ (Δ M : ℕ → ℝ)
    (τ β₁ β₄ : ℝ)
    (I : Set ℕ),
    (∀ k : ℕ, 0 < M k) →
    (0 < τ) →
    (β₄ ∈ Set.Ioo (0 : ℝ) 1) →
    (∀ k : ℕ, k + 1 ∈ I → Δ (k + 1) ≤ β₁ * Δ k) →
    (∀ k : ℕ, k + 1 ∉ I → Δ (k + 1) ≤ β₄ * Δ k) →
    (∀ k : ℕ, τ / M k ≤ Δ k) →
    (∀ k : ℕ, M k ≤ M (k + 1)) →
    (Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) →
    Summable (fun k : ℕ ↦ 1 / M k))

/- On `ℕ`, `Monotone M` is equivalent to the adjacent inequalities `M k ≤ M (k + 1)`. -/
#check (_root_.ReasLib.SplitDecay.summable_reciprocals_of_monotone :
    ∀ (Δ M : ℕ → ℝ)
    (τ β₁ β₄ : ℝ)
    (I : Set ℕ),
    (∀ k : ℕ, 0 < M k) →
    (0 < τ) →
    (β₄ ∈ Set.Ioo (0 : ℝ) 1) →
    (∀ k : ℕ, k + 1 ∈ I → Δ (k + 1) ≤ β₁ * Δ k) →
    (∀ k : ℕ, k + 1 ∉ I → Δ (k + 1) ≤ β₄ * Δ k) →
    (∀ k : ℕ, τ / M k ≤ Δ k) →
    (Monotone M) →
    (Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1))) →
    Summable (fun k : ℕ ↦ 1 / M k))

/- The shifted exceptional subseries on the subtype is the indicator-restricted
series on `ℕ`. Fix `M` and `I` to check this specialization of the general equivalence. -/
section

variable (M : ℕ → ℝ) (I : Set ℕ)

#check (_root_.summable_subtype_iff_indicator
    (s := {k : ℕ | k + 1 ∈ I}) (f := fun k : ℕ ↦ 1 / M (k + 1)) :
    Summable (fun k : {k : ℕ // k + 1 ∈ I} ↦ 1 / M (k + 1)) ↔
      Summable (({k : ℕ | k + 1 ∈ I}).indicator fun k ↦ 1 / M (k + 1)))

end
