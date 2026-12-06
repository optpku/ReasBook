/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Corollary_10_3_1_PrimeDensity

/-!
# Exercise 10.3.4 (source Exercise 10.8): `σ(m, s) = O(1 / log s)` for polylogarithmic `s`

Source (Shoup, §10.3, Exercise 10.8): suppose that `s` is a function of `m` such that
`s = O((log m)^c)` for some positive constant `c`. Then the `s`-rough probability of a uniformly
chosen integer in `[2, m]` satisfies `σ(m, s) = O(1 / log s)`.

Here `σ(m, s)` is `Ch10.roughProbability m s` of Remark 10.3.9 and the claim is formalized as
`(fun m ↦ roughProbability m (s m)) =O[atTop] (fun m ↦ 1 / Real.log (s m))`, under the
polylogarithmic hypothesis `(s m : ℝ) ≤ A * Real.log m ^ c` with `A > 0` and `c > 0`.

The parent estimate with gain `1 / Real.log m` is
`Ch10.roughProbability_isBigO_of_polylog_of_primeCounting`
(`Ch10.Corollary_10_3_1_PrimeDensity`); it follows from Chebyshev's theorem and Mertens'
theorem, and it is an auxiliary input rather than this exercise's conclusion.
-/

@[expose] public section

open Filter Asymptotics

open scoped Asymptotics

namespace Ch10

/-- Exercise 10.3.4 (source Exercise 10.8): if the trial-division bound `s : ℕ → ℕ` satisfies
`s m ≤ A · (log m)^c` eventually, with `A > 0` and `c > 0`, then the `s`-rough probability
`σ(m, s) = Ch10.roughProbability m (s m)` satisfies `σ(m, s) = O(1 / log s)`, i.e.
`(fun m ↦ roughProbability m (s m)) =O[atTop] (fun m ↦ 1 / Real.log (s m))`. -/
theorem roughProbability_isBigO_log_comp_of_polylog (s : ℕ → ℕ) {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hpos : ∀ᶠ m : ℕ in atTop, 2 ≤ s m)
    (hs : ∀ᶠ m : ℕ in atTop, (s m : ℝ) ≤ A * Real.log m ^ c) :
    (fun m : ℕ ↦ roughProbability m (s m)) =O[atTop] (fun m : ℕ ↦ 1 / Real.log (s m)) :=
  sorry

end Ch10

end
