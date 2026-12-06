/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_3_PrimeReciprocalLogSum

/-!
# The self-factor prime-reciprocal-log order `s / (log s)² = O(∑_{p ≤ s} 1 / log p)`

Source (Shoup, §10.3, Proposition 10.3.6, using Exercise 5.3): the chain

`κ(m, s) = O(∑_{p ≤ s} 1 / log p)` together with `∑_{p ≤ s} 1 / log p = Θ(s / (log s)²)` yields

`κ(m, s) = O(s / (log s)²)`. The step that lets the bound be re-expressed with the *bound variable*
`s` itself as the leading factor is the self-factor order `s / (log s)² = O(∑_{p ≤ s} 1 / log p)`,
which is the lower-order half of Exercise 5.3 read in the proposition's own variable `s`.

This module owns that real-analysis content as a reusable bridge over the Ch5 datum
`PrimeReciprocalLogSum.sumPrimeRecipLog`: the one-sided order `sumPrimeRecipLog_self_isBigO` and its
two-sided companion `sumPrimeRecipLog_self_isTheta`. Later §10.3 items can import it directly
instead of pulling in the whole source-facing proposition file.
-/

@[expose] public section

open Filter
open PrimeReciprocalLogSum

namespace Ch10

/-- Proposition 10.3.6 (Exercise 5.3, self-factor form): the comparison function `s / (log s)²` is
`O(∑_{p ≤ s} 1 / log p)`, i.e. `s / (log s)² ≤ C · ∑_{p ≤ s} 1 / log p` for some constant `C ≥ 0`
and all sufficiently large `s`. This is the direction needed to convert the source's
`κ(m, s) = O(∑_{p ≤ s} 1 / log p)` into the stated bound `κ(m, s) = O(s / (log s)²)` in the same
variable `s`. -/
theorem sumPrimeRecipLog_self_isBigO :
    Asymptotics.IsBigO atTop (fun s : ℝ ↦ s / Real.log s ^ 2)
      (fun s : ℝ ↦ sumPrimeRecipLog s) :=
  sorry

/-- Proposition 10.3.6 (Exercise 5.3, self-factor two-sided form): `∑_{p ≤ s} 1 / log p` is
`Θ(s / (log s)²)`, the two-sided order of Exercise 5.3 stated in the proposition's own bound
variable `s`. This is the source-facing bridge recording the textbook's "see Exercise 5.3" step; it
is the `IsTheta` reading of `sumPrimeRecipLog_self_isBigO`. -/
theorem sumPrimeRecipLog_self_isTheta :
    Asymptotics.IsTheta atTop (fun s : ℝ ↦ sumPrimeRecipLog s)
      (fun s : ℝ ↦ s / Real.log s ^ 2) :=
  sorry

end Ch10
