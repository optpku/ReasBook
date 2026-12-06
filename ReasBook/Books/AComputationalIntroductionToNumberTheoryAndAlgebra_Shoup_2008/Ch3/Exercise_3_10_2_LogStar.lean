/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Log

/-!
# The iterated logarithm `log*`

This module is the reusable foundation for `Ch3/Exercise_3_10_2.lean` (source Exercise 3.10.2,
in the §3.6 "Notes" passage on Boolean circuits). The source defines

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 90.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 90. Lean references include `Nat.iteratedLog`.


`iteratedLog n = if 1 < n then iteratedLog (Nat.log2 n) + 1 else 0`

(well founded on `n`, since `n > 1` gives `Nat.log2 n < n`). The source's "minimum number"
characterization is exposed through the `Prop`-valued companion lemmas `Nat.le_iteratedLog_iff`,
`Nat.iteratedLog_spec`, and `Nat.lt_iteratedLog_imp`, so the function itself carries no proof
obligation and no `Classical.choice`.

The source's `log₂` is mathlib's `Nat.log2` (`Nat.log2_eq_log_two : Nat.log2 n = Nat.log 2 n`), and
"the number of applications of `log₂`" is the iterate `Nat.log2^[k]` (`Nat.iterate`).
-/

namespace Nat

public section

/-- The source's iterated logarithm `log*`: the minimum number of applications of `log₂` to `n`
required to obtain a number that is less than or equal to `1`, realized as the recursive function
`iteratedLog n = if 1 < n then iteratedLog (Nat.log2 n) + 1 else 0`. It is `0` at the base cases
`n ≤ 1` and otherwise `1 + log* (Nat.log2 n)`. The recursive value is deterministic and depends on
no proof obligation; the minimum characterization is proved separately as `le_iteratedLog_iff`. -/
def iteratedLog (n : ℕ) : ℕ :=
  if h : 1 < n then iteratedLog (Nat.log2 n) + 1 else 0
termination_by n
decreasing_by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_lt_self 2 (by omega)

/-- The source's defining characterization of `log*`: `log* n ≤ k` exactly when `k` applications
of `log₂` to `n` produce a number that is less than or equal to `1`, i.e.
`Nat.log2^[k] n ≤ 1`. This is the "minimum number of applications ... required to obtain a number
that is less than or equal to 1" read as a specifying `↔`. -/
theorem le_iteratedLog_iff (n k : ℕ) : iteratedLog n ≤ k ↔ Nat.log2^[k] n ≤ 1 :=
  sorry

/-- The value witness for `log*`: `log* n` applications of `log₂` to `n` reach a number that is
less than or equal to `1`, i.e. `Nat.log2^[iteratedLog n] n ≤ 1`. -/
theorem iteratedLog_spec (n : ℕ) : Nat.log2^[iteratedLog n] n ≤ 1 :=
  sorry

/-- The minimality of `log*`: any strictly smaller number of applications fails to reach a number
that is less than or equal to `1`, i.e. `k < log* n` forces `1 < Nat.log2^[k] n`. -/
theorem lt_iteratedLog_imp (n k : ℕ) (h : k < iteratedLog n) : 1 < Nat.log2^[k] n :=
  sorry

/-- The base case `n = 0` of `log*`: `0 ≤ 1`, so no application of `log₂` is needed and
`iteratedLog 0 = 0`. -/
theorem iteratedLog_zero : iteratedLog 0 = 0 :=
  sorry

/-- The base case `n = 1` of `log*`: `1 ≤ 1`, so no application of `log₂` is needed and
`iteratedLog 1 = 0`. -/
theorem iteratedLog_one : iteratedLog 1 = 0 :=
  sorry

end

end Nat
