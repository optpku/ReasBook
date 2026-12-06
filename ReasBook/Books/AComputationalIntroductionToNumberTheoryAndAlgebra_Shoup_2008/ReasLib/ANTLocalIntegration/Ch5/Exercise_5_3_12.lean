/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_12_Asymptotics

/-!
# Exercise 5.3.12: weak Stirling approximation

Source (Shoup, §5.3, source heading "Exercise 5.15"): use Euler's summation formula (Exercise
5.14, `Ch5/Exercise_5_3_11.lean`, owner `euler_summation_formula`) to show that

`Real.log (n!) = n Real.log n - n + (1/2) Real.log n + O(1)`,

and from this conclude that

`n! = Θ((n/e)^n √n)`.

This is the source-facing entry. The book's `Real.log` is `Real.log`, its `n!` is `Nat.factorial`
coerced to `ℝ` as `((n ! : ℕ) : ℝ)`, its `√n` is `Real.sqrt n`, and its `O(1)`/`Θ` are the
two-sided asymptotic orders `Asymptotics.IsBigO` and `Asymptotics.IsTheta` along `Filter.atTop`
on `ℕ`. The `O(1)` assertion is stated literally with the constant comparison function
`fun _ ↦ (1 : ℝ)`; the companion `O(Real.log n)` reading follows from the corrected bridge
`Stirling.log_factorial_isBigO_one_of_isBigO` together with `Stirling.one_isBigO_log`.

The reusable owners, their one-sided halves and their explicit-constant forms live in the
foundation module `Ch5.Exercise_5_3_12_Asymptotics`; the labeled `#check` block records those
owners and the canonical mathlib Stirling declarations identified by the source, and the two
labeled bridge theorems restate the source claims flat in this file. The source's sharper form
`n! ~ (n/e)^n √(2πn)` is mathlib's `Stirling.factorial_isEquivalent_stirling`, recorded by
`#check` only.

The `Θ` claim is stated with a placeholder proof (`:= sorry`); its derivation from the sharper
Stirling equivalence is a proof obligation for later stages, not a hypothesis here.
-/

@[expose] public section

open Nat hiding log log_pow
open Filter Asymptotics

namespace Stirling

-- Canonical owners identified by the source: the order claims, their one-sided halves and their
-- explicit-constant forms live in `Ch5.Exercise_5_3_12_Asymptotics`; the sharper form
-- `n! ~ (n/e)^n √(2πn)` and the effective lower bounds are mathlib's Stirling declarations in
-- namespace `Stirling`. No alias is introduced here.
#check Stirling.log_factorial_isBigO_one
#check Stirling.log_factorial_isBigO_one_of_eventually_pos
#check Stirling.log_factorial_isBigO_one_of_isBigO
#check Stirling.one_isBigO_log
#check Stirling.log_factorial_isBigOWith_one
#check Stirling.factorial_isTheta_exp_sqrt
#check Stirling.factorial_isBigO_exp_sqrt
#check Stirling.exp_sqrt_isBigO_factorial
#check Stirling.factorial_isThetaWith_exp_sqrt
#check Stirling.factorial_isEquivalent_stirling
#check Stirling.le_log_factorial_stirling
#check Stirling.le_factorial_stirling

/-- Exercise 5.3.12 (1): `log (n!) = n log n - n + (1/2) log n + O(1)` as `n → ∞`, i.e.
`(fun n ↦ Real.log ((n ! : ℕ) : ℝ) - ((n : ℝ) * Real.log n - n + Real.log n / 2))
=O[atTop] (fun _ ↦ (1 : ℝ))`
over the reals, the literal reading of the source's `O(1)`. This restates the reusable foundation
owner `Stirling.log_factorial_isBigO_one`; the `O(Real.log n)` variant is obtained from
`Stirling.log_factorial_isBigO_one_of_isBigO` and `Stirling.one_isBigO_log`. -/
theorem log_factorial_isBigO_one' :
    IsBigO atTop
      (fun n : ℕ ↦ Real.log ((n ! : ℕ) : ℝ) - ((n : ℝ) * Real.log n - n + Real.log n / 2))
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- Exercise 5.3.12 (2): `n! = Θ((n/e)^n √n)` as `n → ∞`. This restates the reusable foundation
`Stirling.factorial_isTheta_exp_sqrt` in the source-facing entry, with the book's `n!` the
coerced `((n ! : ℕ) : ℝ)`, the book's `√n` the canonical `Real.sqrt n`, and the chapter's `Θ`
owner `Asymptotics.IsTheta` along `atTop` on `ℕ`. The proof (a separate obligation, not assumed
here) is expected to use the sharper Stirling form `Stirling.factorial_isEquivalent_stirling`
together with `√(2πn) = Θ(√n)`. -/
theorem factorial_isTheta_exp_sqrt' :
    IsTheta atTop (fun n : ℕ ↦ ((n ! : ℕ) : ℝ))
      (fun n : ℕ ↦ (n / Real.exp 1) ^ n * Real.sqrt n) :=
  sorry

end Stirling
