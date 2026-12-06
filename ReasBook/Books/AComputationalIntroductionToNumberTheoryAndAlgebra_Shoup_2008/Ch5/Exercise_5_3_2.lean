/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_2_TotientAsymptotics

/-!
# Exercise 5.3.2: the totient lower bound `φ(n) = Ω(n / log log n)`

Exercise 5.5 of the text (recorded as Exercise 5.3.2 in this project): the previous exercise
showed that `φ(n)` can be as small as about `n / log log n` for infinitely many `n` (the
primorial case, `Ch5/Exercise_5_3_1.lean`). Show that this is the "worst case", in the sense that

`φ(n) = Ω(n / log log n)`.

Here `φ` is mathlib's `Nat.totient` cast to `ℝ`, `log` is `Real.log`, and `Ω` is the chapter's
notation-free reading of `f = Ω(g)` as `g = O(f)`, namely
`IsBigO atTop g f` (following Exercise 5.3(d) of the asymptotics section). The owner of the
mathematics is `Nat.totient_isOmega_logLog` in
`Ch5/Exercise_5_3_2_TotientAsymptotics.lean`, whose companions give the explicit-constant form
`Nat.totient_isBigO_logLog_withConstant` and the primorial sharpness bridge
`Nat.totient_isOmega_logLog_of_isTheta_primorialNth`.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.2: the totient satisfies the worst-case lower bound
`φ(n) = Ω(n / log log n)`, i.e.
`(fun n ↦ (n : ℝ) / Real.log (Real.log n)) =O[atTop] (fun n ↦ (Nat.totient n : ℝ))`, the
reversed `IsBigO` presentation of `Ω` used in this chapter. This is the source-facing entry;
the theorem itself is `Nat.totient_isOmega_logLog`. -/
theorem totient_source_isOmega_logLog :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) / Real.log (Real.log n))
      (fun n : ℕ ↦ (totient n : ℝ)) :=
  totient_isOmega_logLog

end Nat
