/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_3_PrimeReciprocalLogSum

/-!
# Exercise 5.1.3: `∑_{p ≤ x} 1 / log p = Θ(x / (log x)²)`

Source (Shoup, §5.1, Exercise 5.3): show that `∑_{p ≤ x} 1 / log p = Θ(x / (log x)²)`, the sum
running over primes `p` up to `x` and `Θ` being the two-sided asymptotic order of §3.1.

This is the source-facing entry. The reusable summatory object
`PrimeReciprocalLogSum.sumPrimeRecipLog` and its order estimate are owned by the imported
foundation module `Ch5.Exercise_5_1_3_PrimeReciprocalLogSum`. The labelled main declaration
`PrimeReciprocalLogSum.sumPrimeRecipLog_isTheta_source` below restates the book's `Θ` claim flat in
this file, over the book's real index `x` and summand `1 / log p`, following the source-facing
pattern of the neighbouring items `Exercise_5_1_1` and `Exercise_5_1_2`.
-/

@[expose] public section

open Filter

open PrimeReciprocalLogSum

/-- Exercise 5.1.3 (1): the sum `∑_{p ≤ x} 1 / log p` over primes `p` up to `x` satisfies
`∑_{p ≤ x} 1 / log p = Θ(x / (log x)²)`. The book's `Θ` is `Asymptotics.IsTheta`, so this reads as
`(fun x ↦ sumPrimeRecipLog x) =Θ[atTop] (fun x ↦ x / log x ^ 2)`; it is the source-facing
restatement of the reusable foundation `PrimeReciprocalLogSum.sumPrimeRecipLog_isTheta`. -/
theorem sumPrimeRecipLog_isTheta_source :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ sumPrimeRecipLog x)
      (fun x : ℝ ↦ x / Real.log x ^ 2) :=
  sorry

/-- Exercise 5.1.3 (2), upper-order half: the reciprocal-log prime sum is `O(x / (log x)²)`, i.e.
`∑_{p ≤ x} 1 / log p ≤ C · x / (log x)²` for some constant `C ≥ 0` and all sufficiently large `x`.
It is the source-facing restatement of `PrimeReciprocalLogSum.sumPrimeRecipLog_isBigO`. -/
theorem sumPrimeRecipLog_isBigO_source :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ sumPrimeRecipLog x)
      (fun x : ℝ ↦ x / Real.log x ^ 2) :=
  sorry

/-- Exercise 5.1.3 (3), lower-order half: `x / (log x)²` is `O(∑_{p ≤ x} 1 / log p)`, the direction
asserting that the reciprocal-log prime sum is not asymptotically smaller than `x / (log x)²`. It
is the source-facing restatement of
`PrimeReciprocalLogSum.sumPrimeRecipLog_isBigO_of_div_log_sq`. -/
theorem sumPrimeRecipLog_isBigO_of_div_log_sq_source :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ x / Real.log x ^ 2)
      (fun x : ℝ ↦ sumPrimeRecipLog x) :=
  sorry

-- Exercise 5.1.3 (4), explicit-constant view: `∑_{p ≤ x} 1 / log p ≤ C · x / (log x)²`
-- eventually, for some positive constant `C`. The canonical owner is
-- `Asymptotics.IsBigOWith`; the statement is
-- `PrimeReciprocalLogSum.sumPrimeRecipLog_isBigOWith` in the foundation module.
#check PrimeReciprocalLogSum.sumPrimeRecipLog_isBigOWith
