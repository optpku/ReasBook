/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_5_2

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Example 4.5.3 (source §4.5, closing commentary): randomization versus deterministic methods

Source passage (Shoup, §4.5, the commentary paragraph closing the effective two-squares
algorithm):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 107.







## Formalization map

The item introduces no new mathematical owner. Its mathematical content is the pair of existence
statements behind the §4.5 problem — find `β` with `β² = -1` modulo a prime `p ≡ 1 (mod 4)`, then
`r, t` with `p = r² + t²` — together with the (methodological) claim that such a `β` can be found
without randomization. The existence clauses are stated for a general prime `p ≡ 1 (mod 4)`
(the source paragraph is a general remark, the concrete `p = 1009` case being owned by
`Ch4/Example_4_5_2.lean`):

* clause (1) — `exists_sqrt_neg_one_of_modFourEqOne`: a `β : ZMod p` with `β² = -1`;
* clause (2) — `exists_sq_add_sq_of_modFourEqOne`: `r, t : ℕ` with `r² + t² = p`;
* clause (3) — `exists_sq_add_sq_of_deterministic_sq_neg_one`: the source's "the answer is yes"
  reading, i.e. the §4.5 output `p = r² + t²` obtained by a *deterministic* procedure, formalized
  relative to a deterministic-root oracle `β` (`deterministicSqrtNegOne_of_modFourEqOne`), so that
  the randomized/methodological contrast is reflected in the hypotheses rather than asserted as
  unformalizable complexity data.

The existence clauses (1) and (2) are recovered from the canonical mathlib owners
`ZMod.exists_sq_eq_neg_one_iff` (`IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`) and `Nat.Prime.sq_add_sq`
(`p % 4 ≠ 3 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p`), which the source's `p ≡ 1 (mod 4)` hypothesis feeds
via `p % 4 = 1 → p % 4 ≠ 3`.

The source's running-time claims ("polynomial time", "quite impractical"), the failure probability
`1/2^k`, and the cross-references to §3.4, §4.8, and Chapter 9 are *not* formalized: the source
explicitly defers the notion of a probabilistic algorithm to Chapter 9, and the repository has no
cost or probability model available here. They are recorded here as prose context only.

The file carries statements only: every proof body is `:= sorry`.
-/

public section

/-- Example 4.5.3 (1): the §4.5 problem's first step is solvable for every prime `p ≡ 1 (mod 4)` —
there exists `β : ZMod p` with `β² = -1`. This is the existence behind the source's trial-and-error
step (and the deterministic alternatives referenced in §4.8), recovered from the canonical owner
`ZMod.exists_sq_eq_neg_one_iff` (`p % 4 = 1` gives `p % 4 ≠ 3`). -/
theorem exists_sqrt_neg_one_of_modFourEqOne {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ β : ZMod p, β ^ 2 = -1 :=
  sorry

/-- Example 4.5.3 (2): the §4.5 problem's output exists for every prime `p ≡ 1 (mod 4)` — there
exist `r, t : ℕ` with `r² + t² = p`. This is the source's effective Fermat two-squares conclusion,
recovered from the canonical owner `Nat.Prime.sq_add_sq` (`p % 4 = 1` gives `p % 4 ≠ 3`). -/
theorem exists_sq_add_sq_of_modFourEqOne {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ r t : ℕ, r ^ 2 + t ^ 2 = p :=
  sorry

/-- Example 4.5.3 (3): the source's "the answer is yes" reading — the §4.5 output `p = r² + t²` can
be obtained without randomization. The non-randomized method is modeled by an explicit
deterministic root `β` of `-1` (`deterministicSqrtNegOne_of_modFourEqOne`), and the conclusion is
the existence of `r, t : ℕ` with `r² + t² = p`. The determinism contrast lives in the hypothesis;
no complexity function or probabilistic-algorithm model is asserted (Chapter 9 is the source's own
deferral). -/
theorem exists_sq_add_sq_of_deterministic_sq_neg_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (deterministicSqrtNegOne_of_modFourEqOne : ∃ β : ZMod p, β ^ 2 = -1) :
    ∃ r t : ℕ, r ^ 2 + t ^ 2 = p :=
  sorry

-- Canonical anchors for this item: the square-root-of-`-1` criterion and the two-squares existence
-- theorem are the reusable owners behind the source's §4.5 problem and its deterministic variants.
#check @ZMod.exists_sq_eq_neg_one_iff
#check @Nat.Prime.sq_add_sq
#check @Nat.eq_sq_add_sq_of_isSquare_mod_neg_one

end


@[expose] public section

namespace ANT.Ch4

open ANTLocal.IntRAM

/-- The deterministic polynomial-time alternative cited in the source notes. -/
theorem deterministic_two_squares_polynomial_time :
    ∃ program : Program, ∃ K C d exponent : ℕ, 0 < K ∧ 0 < C ∧
      ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
        ∃ root : ZMod p, root ^ 2 = -1 ∧
          let (r, t) := twoSquaresOfRoot p root
          (r : ℤ) ^ 2 + t ^ 2 = p ∧
          ComputesWithin program [(p : ℤ)] [(r : ℤ), t]
            ((K : ℝ) * (bitLength p : ℝ) ^ exponent) C d := by
  sorry

end ANT.Ch4
