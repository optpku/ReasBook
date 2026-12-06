/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise 5.3.12: weak Stirling approximation

Source (Shoup, §5.3, source heading "Exercise 5.15"): use Euler's summation formula
(Exercise 5.14, `Ch5/Exercise_5_3_11.lean`, owner `euler_summation_formula`) to show that

`Real.log (n!) = n Real.log n - n + (1/2) Real.log n + O(1)`,

and from this conclude that

`n! = Θ((n/e)^n √n)`.

The book's `log` is `Real.log`, its `n!` is `Nat.factorial` coerced to `ℝ` as
`((n ! : ℕ) : ℝ)`,
its `√n` is `Real.sqrt n`, and its `O(1)`/`Θ` are the two-sided asymptotic orders
`Asymptotics.IsBigO` and `Asymptotics.IsTheta` along `Filter.atTop` on `ℕ`, exactly as in the
chapter's other estimates (for example `Ch5/Exercise_5_1_1_NthPrime.lean`).

The `O(1)` assertion is recorded literally, as the `IsBigO` statement whose comparison function is
the constant `fun _ ↦ (1 : ℝ)` (equivalently, by `Asymptotics.isBigO_const_iff`, eventual
boundedness of the error term). A generalized comparison-function form and the bridge from the
literal `O(1)` to any eventually positive comparison function are provided as companions.
The sharper form `n! ~ (n/e)^n √(2πn)` mentioned by the source is owned by mathlib as
`Stirling.factorial_isEquivalent_stirling` and is not restated here.

The dependence on Euler's summation formula is a proof input and is therefore not a hypothesis of
these statements.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Nat hiding log log_pow
open Filter Asymptotics

namespace Stirling

/-- Exercise 5.3.12, first claim: the error term in the expansion
`Real.log (n!) - (n Real.log n - n + (1/2) Real.log n)` is `O(1)`, literally with the constant
comparison function `fun _ : ℕ ↦ (1 : ℝ)`. Under `Asymptotics.isBigO_const_iff` this is the
statement that the error term is eventually bounded. -/
theorem log_factorial_isBigO_one :
    IsBigO atTop
      (fun n : ℕ ↦ Real.log ((n ! : ℕ) : ℝ) - ((n : ℝ) * Real.log n - n + Real.log n / 2))
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- Generalized companion of `Stirling.log_factorial_isBigO_one`: the same error term is `O(g)` for
any comparison function `g` that is eventually positive. Taking `g := fun n ↦ Real.log n` gives the
`O(Real.log n)` form of the source claim. -/
theorem log_factorial_isBigO_one_of_eventually_pos (g : ℕ → ℝ)
    (hg : ∀ᶠ n in atTop, 0 < g n) :
    IsBigO atTop
      (fun n : ℕ ↦ Real.log ((n ! : ℕ) : ℝ) - ((n : ℝ) * Real.log n - n + Real.log n / 2)) g :=
  sorry

/-- The source's two readings of `O(1)` agree: an error term that is `O(1)` is `O(g)` for any
eventually positive comparison function `g` (via `1 =O g` and `IsBigO.trans`). This converts the
literal `O(1)` form of `Stirling.log_factorial_isBigO_one` into a comparison-function form. -/
theorem log_factorial_isBigO_one_of_isBigO {error g : ℕ → ℝ}
    (h : IsBigO atTop error (fun _ : ℕ ↦ (1 : ℝ))) (hg : ∀ᶠ n in atTop, 0 < g n) :
    IsBigO atTop error g :=
  sorry

/-- The constant function `1` is `O(Real.log n)`; this is the value witness that lets the source's
`O(1)` be read as `O(Real.log n)`, the specialization used by the source-facing bridge. -/
theorem one_isBigO_log : IsBigO atTop (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ Real.log n) :=
  sorry

/-- Exercise 5.3.12, first claim in explicit-constant form: the error term of the expansion is
bounded by a positive constant, `|Real.log (n!) - (n Real.log n - n + (1/2) Real.log n)| ≤ C`
eventually. This is the readable numeric reading of the source's `O(1)`, making the implicit
constant explicit. -/
theorem log_factorial_isBigOWith_one :
    ∃ C : ℝ, 0 < C ∧ IsBigOWith C atTop
      (fun n : ℕ ↦ Real.log ((n ! : ℕ) : ℝ) - ((n : ℝ) * Real.log n - n + Real.log n / 2))
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- Exercise 5.3.12, second claim: `n! = Θ((n/e)^n √n)` as `n → ∞`, read as
`(fun n ↦ ((n ! : ℕ) : ℝ)) =Θ[atTop] (fun n ↦ (n / Real.exp 1) ^ n * √n)` over the reals, with the
book's `√n` the canonical `Real.sqrt n`. -/
theorem factorial_isTheta_exp_sqrt :
    IsTheta atTop (fun n : ℕ ↦ ((n ! : ℕ) : ℝ))
      (fun n : ℕ ↦ (n / Real.exp 1) ^ n * Real.sqrt n) :=
  sorry

/-- Upper-order half of Exercise 5.3.12: `n! = O((n/e)^n √n)`, i.e. `n! ≤ C · (n/e)^n √n` for
some constant `C ≥ 0` and all sufficiently large `n`. -/
theorem factorial_isBigO_exp_sqrt :
    IsBigO atTop (fun n : ℕ ↦ ((n ! : ℕ) : ℝ))
      (fun n : ℕ ↦ (n / Real.exp 1) ^ n * Real.sqrt n) :=
  sorry

/-- Lower-order half of Exercise 5.3.12: `(n/e)^n √n = O(n!)`, the direction asserting that `n!`
is not asymptotically smaller than `(n/e)^n √n`. -/
theorem exp_sqrt_isBigO_factorial :
    IsBigO atTop (fun n : ℕ ↦ (n / Real.exp 1) ^ n * Real.sqrt n)
      (fun n : ℕ ↦ ((n ! : ℕ) : ℝ)) :=
  sorry

/-- Exercise 5.3.12, second claim in explicit two-sided constant form: there are positive real
constants `c₁, c₂` with `c₁ · (n/e)^n √n ≤ n! ≤ c₂ · (n/e)^n √n` for all sufficiently large `n`.
This is the usable numeric reading of the `Θ` statement, making the implicit constants of
`Stirling.factorial_isTheta_exp_sqrt` explicit. -/
theorem factorial_isThetaWith_exp_sqrt :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ * ((n / Real.exp 1) ^ n * Real.sqrt n) ≤ ((n ! : ℕ) : ℝ) ∧
          ((n ! : ℕ) : ℝ) ≤ c₂ * ((n / Real.exp 1) ^ n * Real.sqrt n) :=
  sorry

end Stirling
