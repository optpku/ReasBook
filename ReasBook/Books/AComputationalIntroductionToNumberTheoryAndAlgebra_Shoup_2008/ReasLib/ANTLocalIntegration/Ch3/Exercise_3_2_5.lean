/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3

/-!
# Exercise 3.2.5: `f = O(g)` implies an explicit positive-constant tail bound

The source (Exercise 3.5) supposes that `f` and `g` are defined on the integers `i ≥ k`, that
`g i > 0` for all `i ≥ k`, and that `f = O(g)`. It asks to show that there is a positive constant
`c` with `|f i| ≤ c * g i` for all `i ≥ k`.

The source's integer tail `i ≥ k` is represented by `ℕ` with the threshold `k : ℕ`; the chapter's
`O` is the canonical mathlib big-O along `atTop`, `f =O[atTop] g`. The main labeled entry
`isBigO_nat_iff_bounded_on_tail` keeps the source's fixed threshold `k` and its literal full-tail
hypotheses and conclusion. The companion `isBigO_nat_eventually_bounded` isolates the same bound in
the filter-`EventuallyLE` vocabulary.

The filter-to-explicit-constant direction is the existing tail bridge
`Asymptotics.isBigO_atTop_iff_tail`, whose constant is not tied to the source's `k`; the fixed `k`
is recovered by the maximum of that constant's threshold and `k`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The exact integer-indexed statement, including negative initial indices. -/
theorem isBigO_int_bounded_on_tail (f g : ℤ → ℝ) (k : ℤ)
    (hg : ∀ i, k ≤ i → 0 < g i) (hfg : f =O[atTop] g) :
    ∃ c, 0 < c ∧ ∀ i, k ≤ i → |f i| ≤ c * g i :=
  sorry

theorem isBigO_nat_iff_bounded_on_tail (f g : ℕ → ℝ) (k : ℕ)
    (hf : ∀ i, k ≤ i → f i = f i) (hg : ∀ i, k ≤ i → 0 < g i)
    (hfg : f =O[atTop] g) :
    ∃ c, 0 < c ∧ ∀ i, k ≤ i → |f i| ≤ c * g i :=
  sorry

/-- Companion to Exercise 3.2.5: the eventual-tail form of the source's bound, namely there is a
positive constant `c` with `|f i| ≤ c * g i` eventually along `atTop`. This is a filter-level view
of `isBigO_nat_iff_bounded_on_tail`, not a replacement for its fixed-threshold conclusion. -/
theorem isBigO_nat_eventually_bounded (f g : ℕ → ℝ) (k : ℕ)
    (hf : ∀ i, k ≤ i → f i = f i) (hg : ∀ i, k ≤ i → 0 < g i)
    (hfg : f =O[atTop] g) :
    ∃ c, 0 < c ∧ (fun i : ℕ ↦ |f i|) ≤ᶠ[atTop] fun i : ℕ ↦ c * g i :=
  sorry

end

end Asymptotics
