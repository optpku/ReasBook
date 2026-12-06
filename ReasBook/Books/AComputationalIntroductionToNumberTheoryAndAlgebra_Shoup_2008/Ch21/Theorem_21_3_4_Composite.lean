/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Compositeness of the AKS input (Shoup §21.2.2, Theorem 21.5 context)

Shoup's Algorithm AKS takes an integer `n > 1` and returns a `Bool`; the correctness theorem of
§21.2.2 is stated for *composite* input, meaning a positive integer `n > 1` that is not prime.

This module owns the reusable predicate `AKS.isComposite n`, a bridge recovering the source's
"composite" wording, together with its `_iff` unfolding to the primitive form
`2 ≤ n ∧ ¬ n.Prime`. No mathlib owner for "composite" exists; the pair `2 ≤ n ∧ ¬ n.Prime` is the
repository convention (cf. Chapter 1 items). The labeled theorem
`AKS.aks_eq_false_of_not_prime` states the primitive form directly.
-/

public section

namespace AKS

/-- Compositeness of the integer `n` under test in Algorithm AKS: `n` is a positive integer
`n > 1` that is not prime, i.e. `2 ≤ n ∧ ¬ n.Prime`. This is the source's notion of "composite"
appearing in Theorem 21.5, where "the input to Algorithm AKS is composite". -/
def isComposite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

/-- Unfolding specification of `AKS.isComposite`: `n` is composite if and only if `2 ≤ n` and `n`
is not prime. This is the intended public surface; downstream statements use it rather than
unfolding the definition. -/
theorem isComposite_iff (n : ℕ) : isComposite n ↔ 2 ≤ n ∧ ¬ n.Prime := by
  unfold isComposite
  rfl

/-- Introduction rule for `AKS.isComposite`: `2 ≤ n` together with `¬ n.Prime` yields
compositeness. -/
theorem isComposite_of (n : ℕ) (hge : 2 ≤ n) (hnp : ¬ n.Prime) : isComposite n :=
  (isComposite_iff n).mpr ⟨hge, hnp⟩

/-- Characterization of compositeness by non-primality: `n` is composite if and only if `2 ≤ n`
and `n` is not prime. -/
theorem isComposite_iff_not_prime (n : ℕ) : isComposite n ↔ 2 ≤ n ∧ ¬ n.Prime :=
  isComposite_iff n

end AKS

end
