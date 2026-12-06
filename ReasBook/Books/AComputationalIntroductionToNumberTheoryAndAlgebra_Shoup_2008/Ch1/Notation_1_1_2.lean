/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EuclideanDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EuclideanDivisionExtensions

/-!
# Notation 1.1.2 (the mod operator)

For `a b : ℤ` with `0 < b`, the source defines `a mod b` as the unique remainder `r` with
`a = b * q + r` and `0 ≤ r < b`. In Lean this is the canonical Euclidean remainder `Int.emod`
(written `a % b`), so this item only identifies an existing notion and introduces no new
function or notation.

The uniqueness of the pair `(q, r)` is `Int.ediv_emod_unique''`; the bounds `0 ≤ a % b < b` for
`0 < b` come from `Int.emod_nonneg` (for `b ≠ 0`) together with `Int.emod_lt_of_pos`; the
reassembly `a = b * (a / b) + a % b` is `Int.emod_add_mul_ediv`.
For negative divisors the source uses the floor quotient, so its all-sign remainder is
`Int.fmod`. The Euclidean identities below apply to the ordinary Euclidean remainder.
-/

/-
Notation 1.1.2 (the mod operator).

Defining `a mod b` for `a b : ℤ`, `0 < b`, as the unique `r` with `a = b * q + r`, `0 ≤ r < b`:
-/
#check (Int.emod : ℤ → ℤ → ℤ)

/-
Notation 1.1.2: uniqueness of `(q, r)` in division with remainder (source Theorem 1.1.5), for any
`b ≠ 0`: `a / b = q ∧ a % b = r` iff `r + b * q = a`, `0 ≤ r` and `r < |b|`.
-/
#check (Int.ediv_emod_unique'' : ∀ {a b r q : ℤ}, b ≠ 0 →
  (a / b = q ∧ a % b = r ↔ r + b * q = a ∧ 0 ≤ r ∧ r < |b|))

/-
Notation 1.1.2: `0 ≤ a % b` for any nonzero divisor `b`.
-/
#check (Int.emod_nonneg : ∀ (a : ℤ) {b : ℤ}, b ≠ 0 → 0 ≤ a % b)

/-
Notation 1.1.2: `a % b < b` for a positive divisor `b`.
-/
#check (Int.emod_lt_of_pos : ∀ (a : ℤ) {b : ℤ}, 0 < b → a % b < b)

/-
Notation 1.1.2: reassembly `a % b + b * (a / b) = a`, equivalently `a = b * (a / b) + a % b`.
-/
#check (Int.emod_add_mul_ediv : ∀ (a b : ℤ), a % b + b * (a / b) = a)

/-
Notation 1.1.2: for `0 < b`, `a % b = a - b * (a / b)` (Remark 1.1.2).
-/
#check (Int.emod_eq_sub_mul_ediv : ∀ (a b : ℤ), 0 < b → a % b = a - b * (a / b))

/-
Notation 1.1.2: `b ∣ a ↔ a % b = 0` via `Int.dvd_iff_emod_eq_zero`.
-/
#check (Int.dvd_iff_emod_eq_zero : ∀ {a b : ℤ}, a ∣ b ↔ b % a = 0)

/-
Notation 1.1.2: for any `b ≠ 0`, the remainder is `a % b = a - b * (a / b)`, extending the
positive-divisor formula to all nonzero divisors.
-/
#check (Int.emod_sub_mul_ediv_of_ne_zero : ∀ (a b : ℤ), b ≠ 0 → a % b = a - b * (a / b))

@[expose] public section
namespace Int

#check Int.floorQuotientRemainder

#check Int.floorRemainder_of_pos

#check @Int.dvd_iff_fmod_eq_zero
end Int
