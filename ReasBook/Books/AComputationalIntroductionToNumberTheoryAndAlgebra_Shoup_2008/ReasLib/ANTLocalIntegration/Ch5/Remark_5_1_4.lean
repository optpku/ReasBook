/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev
public import Mathlib.NumberTheory.Chebyshev

/-!
# Remark 5.1.4: the following theorem gives a lower bound on `π(x)`

Source (Shoup, §5.1, p.106, Remark 5.1.4): a one-sentence forward reference. After recording the
`p`-adic valuation of `n!`, the text observes that "the following theorem gives a lower bound on
`π(x)`" — i.e. the next result (Theorem 5.4 in the book, Chebyshev's lower bound, formalized here as
Theorem 5.1.1 / `Nat.primeCountingReal_isTheta_div_log` and its projections) bounds the
prime-counting function from below.

The remark introduces no new mathematical object. Its `π(x)` is the chapter's canonical
real-indexed prime count `Nat.primeCountingReal` (Notation 5.1.1) and the announced lower bound is
the one-sided order reading `x / log x = O(π(x))` already owned by
`Nat.primeCountingReal_isBigO_of_div_log`. The labelled `#check` block below records that canonical
owner together with the two-sided and explicit-constant forms and mathlib's concrete lower bound
`Chebyshev.pi_ge'`; the labelled theorem `Nat.primeCountingReal_lower_bound` is the source-faithful
reading of the announcement over `Nat.primeCountingReal`.

The remark does not select a numeric constant — the sharp bound `(log 2) / 2 · n / log n` belongs to
Theorem 5.4 (book), not to this forward reference — so the main entry states the qualitative
lower-order bound, and the companion records its explicit positive-constant form. No alias for `π`
is introduced.
-/

@[expose] public section

open Filter

open scoped Asymptotics

namespace Nat

-- Remark 5.1.4: canonical owners of the lower-bound content announced by the remark. The main
-- owner is the one-sided order `x / log x = O(π(x))`; the two-sided Chebyshev order and the
-- explicit-constant upper form are the surrounding §5.1 surface, and `Chebyshev.pi_ge'` is
-- mathlib's concrete numerical lower bound on `π ⌊x⌋₊`. These are library facts, not new data.
#check Nat.primeCountingReal_isTheta_div_log
#check Nat.primeCountingReal_isBigO_of_div_log
#check Nat.primeCountingReal_le_const_mul_div_log
#check Chebyshev.pi_ge'
#check Chebyshev.pi_ge

/-- Remark 5.1.4 (1): the following theorem gives a lower bound on `π(x)`. Read over the chapter's
canonical real-indexed prime count `Nat.primeCountingReal`, the announcement is the one-sided order
`x / log x = O(π(x))` as `x → ∞`, i.e. the prime count is not asymptotically smaller than
`x / log x`; this is the lower-order half of Chebyshev's theorem (Theorem 5.1.1). -/
theorem primeCountingReal_lower_bound :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ x / Real.log x)
      (fun x : ℝ ↦ (primeCountingReal x : ℝ)) :=
  sorry

/-- Remark 5.1.4 (2), explicit-constant form: there is a positive real constant `c` with
`c · x / log x ≤ π(x)` for all sufficiently large `x`, the usable numeric reading of the announced
lower bound `x / log x = O(π(x))`, mirroring the upper form
`Nat.primeCountingReal_le_const_mul_div_log`. -/
theorem primeCountingReal_lower_bound_const :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsBigOWith c atTop (fun x : ℝ ↦ x / Real.log x)
        (fun x : ℝ ↦ (primeCountingReal x : ℝ)) :=
  sorry

end Nat
