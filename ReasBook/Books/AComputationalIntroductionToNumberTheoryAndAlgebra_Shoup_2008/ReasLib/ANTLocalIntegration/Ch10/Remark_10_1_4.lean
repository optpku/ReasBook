/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_4_Test

/-!
# Remark 10.1.4 (source §10.2): correctness of the one-sided-error primality test

Source (Shoup, §10.2):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 325.




The template it quantifies over — the set `Lₙ ⊆ Zₙ⁺`, its decision procedure, the prime/composite
conditions on `Lₙ`, and the `k`-round procedure — is the reusable owner
`Ch10.OneSidedPrimalityTest` in `Ch10.Remark_10_1_4_Test`. The remark's two independent clauses are
recorded here as the labeled entries `oneSidedPrimalityTest_prime_always_true` (1),
`oneSidedPrimalityTest_composite_passProb_le` (2), together with the `c = 1/2`, `k = 100`
specialization of clause (2) as an `ENNReal` bound
`oneSidedPrimalityTest_half_hundred_passProb_le` (3) and its real-valued companion
`oneSidedPrimalityTest_half_hundred_passProb_toReal_le` (3). For composite `n` the output that
differs from the true primality status is the output `true`, so the "probability that the output is
wrong" of the source is the pass probability `T.passProb k hne` of the pass event
`T.passEvent k`, bounded through `Ch10.OneSidedPrimalityTest.passProb_eq_pow_passChance` and
`Ch10.OneSidedPrimalityTest.passChance_le_of_card`.
-/

public section

namespace Ch10

/-- Remark 10.1.4 (1) (Shoup §10.2): if `n` is prime, the `k`-round algorithm always outputs
`true`. Given the template `T` and the hypothesis `Nat.Prime n`, the stored condition `T.prime_L`
makes the test set `T.L` the units of `ZMod n`. Every sampled residue is drawn from
`Zₙ⁺ = {a : ZMod n // a ≠ 0}`, and for a prime modulus each non-zero residue is a unit, so every
sampled residue lies in `T.L` and `T.passes` returns `true` on every draw. -/
theorem oneSidedPrimalityTest_prime_always_true (T : OneSidedPrimalityTest n c)
    (hn : Nat.Prime n) (k : ℕ) (αs : T.sampleType k) :
    T.passes k (fun i ↦ (αs i).1) = true :=
  sorry

/-- Remark 10.1.4 (2) (Shoup §10.2): if `n` is composite, the `k`-round algorithm outputs `true`
with probability at most `c ^ k`. The stored condition `T.composite_card` gives `|Lₙ| ≤ c·(n-1)`
(`OneSidedPrimalityTest.passChance_le_of_card`), the `k` independent uniform draws on `Zₙ⁺` factor
the pass probability (`OneSidedPrimalityTest.passProb_eq_pow_passChance`), so the pass probability
`T.passProb k` of the explicit sampling event `T.passEvent k` is at most `c ^ k`. The source's
"independently and uniformly from Zₙ⁺" is built into `T.sampleLaw`, the product of the `k` uniform
non-zero-residue laws. -/
theorem oneSidedPrimalityTest_composite_passProb_le (T : OneSidedPrimalityTest n c)
    (hn : ¬ Nat.Prime n) (k : ℕ) [NeZero n] (hne : 2 ≤ n) :
    T.passProb k hne ≤ ENNReal.ofReal c ^ k :=
  sorry

/-- Remark 10.1.4 (3) (Shoup §10.2), `ENNReal` form for `c = 1/2` and `k = 100`: for composite
`n` and a template `T` with `c = 1/2`, the pass probability `T.passProb 100 hne` of the pass event
`T.passEvent 100` (the event that the algorithm outputs `true`, which for composite `n` is the
wrong output) is at most `ENNReal.ofReal ((1/2 : ℝ) ^ 100)`. This is the specialization of the
general bound `oneSidedPrimalityTest_composite_passProb_le` to `c = 1/2`, `k = 100`. -/
theorem oneSidedPrimalityTest_half_hundred_passProb_le
    (T : OneSidedPrimalityTest n (1 / 2)) (hn : ¬ Nat.Prime n) [NeZero n] (hne : 2 ≤ n) :
    T.passProb 100 hne ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) :=
  sorry

/-- Remark 10.1.4 (3) (Shoup §10.2), real-valued form for `c = 1/2` and `k = 100`: for
composite `n` and a template `T` with `c = 1/2`, the real pass probability
`(T.passProb 100 hne).toReal` of the pass event `T.passEvent 100`, i.e. the source's probability
that the output is wrong for composite `n`, is at most `(1/2 : ℝ) ^ 100`. Obtained from
`oneSidedPrimalityTest_half_hundred_passProb_le` by monotonicity of `ENNReal.toReal`. The
qualitative claim that this is "just as good as zero" is commentary, not a formal clause. -/
theorem oneSidedPrimalityTest_half_hundred_passProb_toReal_le
    (T : OneSidedPrimalityTest n (1 / 2)) (hn : ¬ Nat.Prime n) [NeZero n] (hne : 2 ≤ n) :
    (T.passProb 100 hne).toReal ≤ (1 / 2 : ℝ) ^ 100 :=
  sorry

end Ch10
