/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.SumTwoSquaresUnique

/-!
# Exercise 2.10.10 (Shoup, Exercise 2.42): a prime's two-square representation is unique up to signs

Source: suppose `p` is an odd prime, and that `r ^ 2 + t ^ 2 = p` for some integers `r, t`. If
`x, y` are integers with `x ^ 2 + y ^ 2 = p`, then `(x, y)` must be `(±r, ±t)` or `(±t, ±r)`.

Translation dictionary: "`p` is an odd prime" is `[Fact p.Prime]` for primality together with the
explicit source hypothesis `Odd p`; "`r ^ 2 + t ^ 2 = p`" is `hr : r ^ 2 + t ^ 2 = (p : ℤ)`;
"`(x, y)` must be `(±r, ±t)`" is the branch `(x = r ∨ x = -r) ∧ (y = t ∨ y = -t)`; "or
`(±t, ±r)`" is the branch `(x = t ∨ x = -t) ∧ (y = r ∨ y = -r)`. The prose "must be" is a
uniqueness/classification claim, so the entry is a theorem, not a definition.

The reusable shared owner is `ReasLib.NumberTheory.SumTwoSquaresUnique`, which provides the
sign-sensitive classification `Int.sq_add_sq_prime_unique`.
-/

public section

/-
Exercise 2.10.10 (Shoup, Exercise 2.42): if `p` is an odd prime and both `(r, t)` and
`(x, y)` are integer solutions of `u ^ 2 + v ^ 2 = p`, then `(x, y)` is `(±r, ±t)` or
`(±t, ±r)`, i.e. `(x = r ∨ x = -r) ∧ (y = t ∨ y = -t)`, or
`(x = t ∨ x = -t) ∧ (y = r ∨ y = -r)`. -/
#check (Int.sq_add_sq_prime_unique :
  ∀ {p : ℕ}, [Fact p.Prime] → Odd p → ∀ {r t : ℤ},
    r ^ 2 + t ^ 2 = (p : ℤ) → ∀ {x y : ℤ},
      x ^ 2 + y ^ 2 = (p : ℤ) →
        ((x = r ∨ x = -r) ∧ (y = t ∨ y = -t)) ∨ ((x = t ∨ x = -t) ∧ (y = r ∨ y = -r)))

end
