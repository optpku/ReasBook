/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Composite

public section

/-!
# Definition 1.1.3

The source says: if `n > 1` but `n` is not prime, then `n` is composite; and the number `1` is
neither prime nor composite. Compositeness is the predicate `Nat.Composite` (`2 ≤ n` and
`¬ n.Prime`) with its characterization `Nat.composite_iff`, the prime-direction of the `1` clause
is mathlib's `Nat.not_prime_one`, and the composite direction is `Nat.not_composite_one`.
-/

namespace Nat

/- Definition 1.1.3: `n > 1` and `n` not prime means `n` is composite, i.e.
`n.Composite ↔ 2 ≤ n ∧ ¬ n.Prime`. -/
#check (Nat.Composite : ℕ → Prop)
#check (Nat.composite_iff : ∀ n : ℕ, n.Composite ↔ 2 ≤ n ∧ ¬ n.Prime)

/- Definition 1.1.3: the number `1` is not prime and not composite. -/
#check (Nat.not_prime_one : ¬ Nat.Prime 1)
#check (Nat.not_composite_one : ¬ Nat.Composite 1)

end Nat

end
