/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_22

/-!
# Definition 3.7.3: perfect powers

The source (Definition 3.7.3, the definition clause of Exercise 3.31) reads:

> An integer `n > 1` is called a *perfect power* if `n = a ^ b` for some integers `a > 1` and
> `b > 1`.

The canonical owner of this notion is `Nat.IsPerfectPower`, already introduced as reusable
foundation in `Ch3.Exercise_3_7_22_PerfectPower`:

`Nat.IsPerfectPower n := 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n`.

The source's `n > 1` is the carrier hypothesis (the source's integers are positive, `n` and both
witnesses `a, b` exceed `1`), so the `ℕ`-valued predicate is faithful: `n > 1` together with
`a > 1`, `b > 1` forces `a ≥ 2` and hence `b ≤ log₂ n`, which is why the `ℕ` model loses nothing.

This item reuses that owner rather than re-declaring it, and adds only the thin, source-facing
labeled bridge: the defining characterization in the source's own clause structure, the
nondegeneracy side condition `n > 1`, and the explicit `a ^ b = n` witness form.
-/

public section

namespace Nat

/-- Definition 3.7.3 (1): the source's definition of a perfect power realized by the canonical
owner `Nat.IsPerfectPower` — `n > 1` and `n = a ^ b` for some integers `a > 1` and `b > 1`, i.e.
`Nat.IsPerfectPower n ↔ 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n`. -/
theorem isPerfectPower_three_seven_three_iff (n : ℕ) :
    IsPerfectPower n ↔ 1 < n ∧ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n :=
  sorry

/-- Definition 3.7.3 (2): the source's side condition, a perfect power `n` is nondegenerate,
`1 < n`; this is the projection of the definition's `n > 1` clause. -/
theorem one_lt_of_isPerfectPower {n : ℕ} (h : IsPerfectPower n) : 1 < n :=
  sorry

/-- Definition 3.7.3 (3): the source's witness clause, a perfect power `n` admits integers
`a > 1` and `b > 1` with `n = a ^ b`; this is the projection of the `∃ a b, 1 < a ∧ 1 < b ∧
a ^ b = n` clause. -/
theorem exists_pow_eq_of_isPerfectPower {n : ℕ} (h : IsPerfectPower n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n :=
  sorry

/-- Definition 3.7.3 (4): the converse introduction rule, given `1 < n` and a representation
`1 < a`, `1 < b`, `a ^ b = n`, the integer `n` is a perfect power in the sense of the source. -/
theorem isPerfectPower_of_exists_pow {n : ℕ} (hn : 1 < n)
    (h : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n) : IsPerfectPower n :=
  sorry

end Nat

-- Definition 3.7.3: canonical anchors for the perfect-power notion.
#check Nat.IsPerfectPower
#check Nat.isPerfectPower_iff
#check Nat.isPerfectPower_iff_exists_exponent
#check Nat.exists_pow_eq_of_isPerfectPower
#check Nat.isPerfectPower_of_exists_pow
