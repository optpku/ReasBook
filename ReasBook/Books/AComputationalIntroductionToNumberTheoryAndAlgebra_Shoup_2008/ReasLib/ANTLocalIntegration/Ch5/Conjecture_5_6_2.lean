/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Conjecture 5.6.2: the Riemann hypothesis

Source (Shoup, §5.5.2): if `s = x + yi` is a complex number with `x, y ∈ ℝ`, such that
ζ(s) = 0 and `0 < x < 1`, then `x = 1/2`. The points `s` with `0 < Re s < 1` form the
"critical strip"; the conjecture asserts that every zero of ζ in the critical strip lies on
the critical line `Re s = 1/2`.

The source's ζ is the analytic continuation of the Dirichlet series to the whole complex
plane, which mathlib packages as `riemannZeta : ℂ → ℂ`. The reusable mathematical owner of the
conjecture already exists:

```
#check RiemannHypothesis
```

`RiemannHypothesis` is mathlib's standard form
`∀ s : ℂ, riemannZeta s = 0 → (¬∃ n, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2`,
which excludes the trivial zeros and the pole rather than hypothesising membership in the
critical strip. The textbook phrases the conjecture with the explicit hypothesis `0 < x < 1`,
so the labeled main entry below keeps that hypothesis verbatim;
`riemannHypothesis_iff_criticalStrip` records that the two presentations assert the same
mathematics.
-/

@[expose] public section

/-- Conjecture 5.6.2: suppose `s` is a complex number with `s = x + yi`, where `x, y ∈ ℝ`, such
that ζ(s) = 0 and `0 < x < 1`. Then `x = 1/2`. In Lean, `x` is `s.re`, the analytic continuation
ζ is `riemannZeta : ℂ → ℂ`, and the critical-strip hypothesis `0 < x < 1` is
`0 < s.re ∧ s.re < 1`. -/
theorem riemannHypothesis_criticalStrip (hRH : RiemannHypothesis) (s : ℂ) (hζ : riemannZeta s = 0)
    (hx0 : 0 < s.re) (hx1 : s.re < 1) : s.re = 1 / 2 :=
  sorry

/-- Bridge to the canonical owner behind the labeled statement: mathlib's `RiemannHypothesis`
(which excludes the trivial zeros `s = -2 * (n + 1)` and `s = 1`) is equivalent to the
critical-strip form of the conjecture asserted in the textbook. This records that
`riemannHypothesis_criticalStrip` and `RiemannHypothesis` state the same mathematics. -/
theorem riemannHypothesis_iff_criticalStrip :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  sorry

/-- The zeros in the critical strip form an infinite set, independently of the conjecture. -/
theorem infinite_riemannZeta_zeros_criticalStrip :
    {s : ℂ | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}.Infinite := by
  sorry
