/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Decimal repunits

The numbers `9, 99, 999, ...` from Shoup's Exercise 2.29 (item Exercise 2.7.4) are `9` times the
decimal repunits `1, 11, 111, ...`, i.e. `9 * (10 ^ n - 1) / 9` for `n ≥ 1`. This module owns the
concrete sequence `Nat.repunit n = (10 ^ n - 1) / 9` together with its basic arithmetic API: the
elimination lemma `Nat.nine_mul_repunit`, the digit-appending law `Nat.repunit_add`, the literal
values `Nat.repunit_one`, `Nat.repunit_two`, `Nat.repunit_three`, and the source's literal numbers
as `Nat.nine_mul_repunit_one` etc.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace Nat

/-- The `n`-th decimal repunit `(10 ^ n - 1) / 9`, i.e. the number whose `n` decimal digits are all
`1`. Thus `repunit 1 = 1`, `repunit 2 = 11`, `repunit 3 = 111`; the source's numbers
`9, 99, 999, ...` are `9 * repunit n`. -/
def repunit (n : ℕ) : ℕ := (10 ^ n - 1) / 9

/-- Elimination lemma for `Nat.repunit`: multiplying the `n`-th repunit by `9` recovers
`10 ^ n - 1`. -/
theorem nine_mul_repunit (n : ℕ) : 9 * repunit n = 10 ^ n - 1 :=
  sorry

/-- Appending the `n`-digit repunit to an `m`-digit block: the `(m + n)`-th repunit is
`10 ^ m` times the `n`-th repunit plus the `m`-th repunit. -/
theorem repunit_add (m n : ℕ) : 10 ^ m * repunit n + repunit m = repunit (m + n) :=
  sorry

/-- The zeroth repunit vanishes: there is no positive number with zero digits. -/
theorem repunit_zero : repunit 0 = 0 :=
  sorry

/-- The first repunit is `1`. -/
theorem repunit_one : repunit 1 = 1 :=
  sorry

/-- The second repunit is `11`. -/
theorem repunit_two : repunit 2 = 11 :=
  sorry

/-- The third repunit is `111`. -/
theorem repunit_three : repunit 3 = 111 :=
  sorry

/-- The source's first literal number is `9 * repunit 1 = 9`. -/
theorem nine_mul_repunit_one : 9 * repunit 1 = 9 :=
  sorry

/-- The source's second literal number is `9 * repunit 2 = 99`. -/
theorem nine_mul_repunit_two : 9 * repunit 2 = 99 :=
  sorry

/-- The source's third literal number is `9 * repunit 3 = 999`. -/
theorem nine_mul_repunit_three : 9 * repunit 3 = 999 :=
  sorry

end Nat

end
