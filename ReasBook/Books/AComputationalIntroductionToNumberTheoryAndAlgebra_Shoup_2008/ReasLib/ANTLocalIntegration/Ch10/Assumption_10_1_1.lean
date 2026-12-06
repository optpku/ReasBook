/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The Miller–Rabin standing assumption (source §10.2, Assumption 10.1.1)

Source (Shoup, §10.2, Assumption 10.1.1): *"We assume for the remainder of this section that the
number `n` we are testing for primality is an odd integer greater than 1."*

This module owns the reusable `Prop`-valued predicate `Ch10.IsMillerRabinInput n`, the single
section-wide side condition on the candidate `n`. It carries no data: it is exactly the
conjunction `Odd n ∧ 1 < n`, so later §10.2 items can assume
`h : Ch10.IsMillerRabinInput n` uniformly and recover an individual clause through the projection
lemmas `isMillerRabinInput_odd` / `isMillerRabinInput_one_lt`. The predicate deliberately does not
assert primality: the whole point of the Miller–Rabin test is that `n` may be composite.
-/

@[expose] public section

namespace Ch10

/-- **Assumption 10.1.1.** We assume for the remainder of this section that the number `n` we
are testing for primality is an odd integer greater than `1`. Formally, `IsMillerRabinInput n`
asserts the conjunction `Odd n ∧ 1 < n` for the candidate natural number `n`. -/
def IsMillerRabinInput (n : ℕ) : Prop :=
  Odd n ∧ 1 < n

/-- Normal form of the standing hypothesis: `IsMillerRabinInput n` holds exactly when `n` is odd
and `1 < n`. Downstream statements rewrite with this rather than unfolding the definition body. -/
theorem isMillerRabinInput_def (n : ℕ) : IsMillerRabinInput n ↔ Odd n ∧ 1 < n :=
  Iff.rfl

/-- The oddness clause of the standing hypothesis: `IsMillerRabinInput n` implies `n` is odd, the
source's "`n` is an odd integer". -/
theorem isMillerRabinInput_odd (n : ℕ) (h : IsMillerRabinInput n) : Odd n :=
  h.1

/-- The size clause of the standing hypothesis: `IsMillerRabinInput n` implies `1 < n`, the
source's "greater than 1". -/
theorem isMillerRabinInput_one_lt (n : ℕ) (h : IsMillerRabinInput n) : 1 < n :=
  h.2

/-- Assembly form of the standing hypothesis: an odd `n` with `1 < n` satisfies
`IsMillerRabinInput n`. -/
theorem isMillerRabinInput_of (n : ℕ) (hodd : Odd n) (hgt : 1 < n) : IsMillerRabinInput n :=
  ⟨hodd, hgt⟩

end Ch10
