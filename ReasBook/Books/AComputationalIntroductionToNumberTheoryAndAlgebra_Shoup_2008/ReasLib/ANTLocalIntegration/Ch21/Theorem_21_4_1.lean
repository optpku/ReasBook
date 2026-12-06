/-
Authors: Yankun Wang
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Theorem 21.4.1 (book: Appendix A6): rearrangement of a non-negative convergent series

Source (Shoup, Appendix A6, keyed as Theorem 21.4.1): if the terms `x_i` of an infinite series
`∑_{i = 1}^∞ x_i` are non-negative and the series converges to a value `y`, then any infinite
series whose terms are a rearrangement of the `x_i`'s converges to the *same* value `y`.

A rearrangement of `ℕ`-indexed terms is a permutation `σ : Equiv.Perm ℕ`; the source's phrase
"converges to a value `y`" is the predicate `HasSum f y`, whose value is preserved. The
rearrangement-invariance of the value is the canonical mathlib fact `Equiv.tsum_eq`, recorded in the
labeled `#check` block below and reused (not aliased) by the source-facing theorem
`tsum_perm_eq_of_nonneg`, which additionally keeps the source's non-negativity hypothesis.

The following sentence of the source, about absolutely convergent series, is a separate clause and
is not formalized under this label.
-/

@[expose] public section

-- The canonical owner of "a rearrangement does not change the value of an infinite sum".
#check @Equiv.tsum_eq

/-- Theorem 21.4.1 (1) (book: Appendix A6): a rearrangement of a non-negative convergent series
converges to the same value. If `f : ℕ → ℝ` is non-negative, `σ : Equiv.Perm ℕ` is a rearrangement
of the index set, and `f` is summable, then `∑' n, f (σ n) = ∑' n, f n`: the rearranged terms have
the same infinite sum. This is the source-facing `tsum`-level form, obtained from the canonical
reindexing identity `Equiv.tsum_eq`. -/
theorem tsum_perm_eq_of_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (h : Summable f)
    (σ : Equiv.Perm ℕ) :
    ∑' n, f (σ n) = ∑' n, f n :=
  sorry

/-- Theorem 21.4.1 (2) (book: Appendix A6): a rearrangement of a non-negative convergent series
converges to the same value, stated at the level of the source's convergence-to-`y` wording. If
`f : ℕ → ℝ` is non-negative, `σ : Equiv.Perm ℕ` is a rearrangement, and `f` has sum `y`
(`HasSum f y`), then the rearranged series `fun n ↦ f (σ n)` also has sum `y`. -/
theorem hasSum_perm_of_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (σ : Equiv.Perm ℕ) (y : ℝ)
    (hy : HasSum f y) :
    HasSum (fun n ↦ f (σ n)) y :=
  sorry
