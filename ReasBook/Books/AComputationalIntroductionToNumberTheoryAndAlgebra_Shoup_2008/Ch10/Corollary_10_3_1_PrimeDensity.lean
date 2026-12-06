/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_9
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Rough-probability decay under a subexponential trial-division bound (Corollary 10.3.1)

Source (Shoup, §10.3): the naive sieve bound of Theorem 10.5 says something non-trivial only for
small `s`; using Chebyshev's theorem on prime density together with Mertens' theorem it implies

`σ(m, s) = O(1 / log s)`   (10.9)

whenever `s = O((log m)^c)` for a positive constant `c` (Exercise 10.8). Here `σ(m, s)` is the
`Ch10.roughProbability` datum of Remark 10.3.9 and the prime-density input is the Chebyshev
theorem `Nat.primeCountingReal_isTheta_div_log` of Theorem 5.1.1 (the Mertens step is owned by
`Ch5.PrimeReciprocalLogSum.sumPrimeRecipLog_isTheta`).

This reusable module records the asymptotic claim in the two equivalent hypothesis regimes a
proof may use — a polylogarithmic bound on `s`, and a prime-counting bound
`π(s) = O(s (log s)^c)` — plus a real-indexed bridge matching the growth variable `ℓ` of §10.3.
The source-facing labelled entry stays in `Ch10/Corollary_10_3_1.lean`.
-/

@[expose] public section

open Filter Asymptotics

open scoped Asymptotics

namespace Ch10

/-- Corollary 10.3.1, prime-counting regime: if the trial-division bound `s : ℕ → ℕ` satisfies
`π(s m) ≤ B · s m · (log (s m))^c` eventually, with `B > 0` and `c > 0`, then the `s`-rough
probability of Remark 10.3.9 decays like `1 / log m`:
`(fun m ↦ roughProbability m (s m)) =O[atTop] (fun m ↦ 1 / Real.log m)`. This is the form in
which the conclusion (10.9) follows from Chebyshev's theorem on prime density together with
Mertens' theorem; the bound is uniform in `m`. -/
theorem roughProbability_isBigO_of_nat_polylog_of_primeCounting (s : ℕ → ℕ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c)
    (hπ : ∀ᶠ m : ℕ in atTop,
      (Nat.primeCounting (s m) : ℝ) ≤ B * (s m : ℝ) * (Real.log (s m)) ^ c) :
    (fun m : ℕ ↦ roughProbability m (s m)) =O[atTop] (fun m : ℕ ↦ 1 / Real.log m) :=
  sorry

/-- Corollary 10.3.1, polylogarithmic regime (Exercise 10.8): if the trial-division bound
`s : ℕ → ℕ` satisfies `s m ≤ A · (log m)^c` eventually, with `A > 0` and `c > 0`, then the
`s`-rough probability of Remark 10.3.9 decays like `1 / log s`:
`(fun m ↦ roughProbability m (s m)) =O[atTop] (fun m ↦ 1 / Real.log m)`. This is (10.9) under
the source hypothesis `s = O((log m)^c)`, obtained from the prime-counting regime by Chebyshev's
theorem and Mertens' theorem. -/
theorem roughProbability_isBigO_of_polylog_of_primeCounting (s : ℕ → ℕ) {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in atTop, (s m : ℝ) ≤ A * Real.log m ^ c) :
    (fun m : ℕ ↦ roughProbability m (s m)) =O[atTop] (fun m : ℕ ↦ 1 / Real.log m) :=
  sorry

/-- Corollary 10.3.1, real-indexed bridge: for a real trial-division bound `s : ℝ → ℝ` that is
eventually nonnegative and satisfies `s x ≤ A · (log x)^c` with `A > 0` and `c > 0`, the
`σ`-probability read at the integer sizes `⌊x⌋₊` and `⌊s x⌋₊` decays like `1 / log x`. This is
the growth-variable presentation of (10.9) used in the §10.3 running-time chain, where `σ` is a
function of the real size `ℓ`. -/
theorem roughProbability_isBigO_of_re_polylog_of_primeCounting (s : ℝ → ℝ) {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c)
    (hs : ∀ᶠ x : ℝ in atTop, 0 ≤ s x ∧ s x ≤ A * Real.log x ^ c) :
    (fun x : ℝ ↦ roughProbability ⌊x⌋₊ ⌊s x⌋₊) =O[atTop] (fun x : ℝ ↦ 1 / Real.log x) :=
  sorry

end Ch10

end
