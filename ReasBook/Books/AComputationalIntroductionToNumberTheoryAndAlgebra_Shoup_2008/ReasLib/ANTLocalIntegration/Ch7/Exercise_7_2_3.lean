/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Exercise 7.2.3: the integer cast `n · 1_R` in a ring of characteristic `m > 0`

Shoup, §7.1.2, Exercise 7.5 (carried under this item's label `Exercise 7.2.3`): let `R` be a ring
of characteristic `m > 0` and let `n` be an integer. Then

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 191.



Translation: the source's `n · 1_R` is the canonical integer cast `(n : R)`, `m · 1_R` is `(m : R)`,
and "`R` has characteristic `m`" is mathlib's canonical `CharP R m` owner. The source's gcd is
`Int.gcd n m`, its "`gcd(n, m) = 1`" is both `Int.gcd n m = 1` and the coprime predicate
`n.natAbs.Coprime m`; clause (c) is mathlib's `CharP.intCast_eq_zero_iff`
(`(n : R) = 0 ↔ (m : ℤ) ∣ n`) and, without `m`, `ringChar R ∣ n.natAbs`. The source's "zero
divisor" is the project's `Ch7.IsZeroDivisor` predicate from `Ch7.Remark_7_2_1` (a non-zero
element with a non-zero annihilator), matching §7.1.2 vocabulary; this mathlib version has no
shipped `IsZeroDivisor`.

The three letters are independent clauses, so they are stated as the atomic theorems
`exercise_7_2_3_intCast_isUnit_of_gcd_eq_one` (a),
`exercise_7_2_3_intCast_isZeroDivisor_of_gcd` (b), and
`exercise_7_2_3_intCast_eq_zero_iff_dvd` (c). Clause (b) keeps the source's full hypothesis
`1 < gcd(n, m) < m`; neither bound can be dropped (for `R = ZMod 2`, `n = 0` one has
`gcd = 2 = m` and `(n : R) = 0`, so the upper bound is essential). The source's "otherwise" in (c)
is the divisibility branch `m ∣ n`, so it is exposed both as the `_iff` form and as the
contrapositive surface `exercise_7_2_3_intCast_ne_zero_of_not_dvd`. The `_iff` companions
`exercise_7_2_3_intCast_isUnit_iff_coprime` and `exercise_7_2_3_zmod_isUnit_iff_coprime` expose
clause (a) through the canonical `ZMod m` model owner (`ZMod.isUnit_iff_coprime`).
-/

public section

universe u

namespace Ch7

/-- Exercise 7.2.3 (a): if `R` is a ring of characteristic `m` and the integer `n` satisfies
`gcd(n, m) = 1`, then the integer cast `n · 1_R = (n : R)` is a unit. Here and below
`m · 1_R` is the cast `(m : R)` and the source's `gcd(n, m)` is `Int.gcd n m`. -/
theorem exercise_7_2_3_intCast_isUnit_of_gcd_eq_one {R : Type u} [Ring R] {m : ℕ} [CharP R m]
    (n : ℤ) (h : Int.gcd n m = 1) : IsUnit (n : R) :=
  sorry

/-- Exercise 7.2.3 (b): if `R` is a ring of characteristic `m > 0` and the integer `n` satisfies
`1 < gcd(n, m) < m`, then the integer cast `n · 1_R = (n : R)` is a zero divisor in the source's
§7.1.2 sense (`Ch7.IsZeroDivisor`: a non-zero element with a non-zero annihilator). The hypotheses
are the source condition verbatim: `hm : 0 < m`, `h : 1 < Int.gcd n m` and
`hlt : Int.gcd n m < m`. Both bounds are needed: dropping `hlt` is false for `R = ZMod 2`,
`n = 0`. -/
theorem exercise_7_2_3_intCast_isZeroDivisor_of_gcd {R : Type u} [Ring R] {m : ℕ} [CharP R m]
    (n : ℤ) (hm : 0 < m) (h : 1 < Int.gcd n m) (hlt : Int.gcd n m < m) :
    IsZeroDivisor (n : R) :=
  sorry

/-- Exercise 7.2.3 (c): if `R` is a ring of characteristic `m` and the integer `n` is divisible by
`m`, then the integer cast `n · 1_R = (n : R)` vanishes. This is exactly mathlib's
`CharP.intCast_eq_zero_iff`, stated here as the source-facing `_iff` form with the divisibility
`(m : ℤ) ∣ n` on `ℤ`. -/
theorem exercise_7_2_3_intCast_eq_zero_iff_dvd {R : Type u} [Ring R] {m : ℕ} [CharP R m]
    (n : ℤ) : (n : R) = 0 ↔ (m : ℤ) ∣ n :=
  sorry

/-- Exercise 7.2.3 (c), "otherwise" surface: if `R` is a ring of characteristic `m > 0` and
`m` does not divide the integer `n`, then `n · 1_R = (n : R)` is non-zero. This is the
contrapositive of the divisibility clause (c): the source's "otherwise, `n · 1_R = 0`" branch is
the divisibility branch `m ∣ n`, not merely non-coprimality (`R = ZMod 4`, `n = 2` is not coprime
to `m` yet `(n : R) ≠ 0`). -/
theorem exercise_7_2_3_intCast_ne_zero_of_not_dvd {R : Type u} [Ring R] {m : ℕ} [CharP R m]
    (n : ℤ) (hm : 0 < m) (h : ¬ (m : ℤ) ∣ n) : (n : R) ≠ 0 :=
  sorry

/-- Exercise 7.2.3 (a), canonical `_iff` form: for a ring `R` of characteristic `m`, the integer
cast `(n : R)` is a unit if and only if `gcd(n, m) = 1`. This is clause (a) together with its
converse, phrased through the source's gcd `Int.gcd n m = 1`. -/
theorem exercise_7_2_3_intCast_isUnit_iff_coprime {R : Type u} [Ring R] {m : ℕ} [CharP R m]
    (n : ℤ) (hm : 0 < m) : IsUnit (n : R) ↔ Int.gcd n m = 1 :=
  sorry

/-- Exercise 7.2.3 (a) in the canonical model: for natural numbers `m`, `n`, the residue `n` is a
unit in `ZMod m` if and only if `gcd(n, m) = 1`. The ring `ZMod m` is mathlib's canonical model of
characteristic `m`, and this is the source's unit criterion read through the shipped owner
`ZMod.isUnit_iff_coprime` (`IsUnit (n : ZMod m) ↔ n.Coprime m`), with the coprime predicate
`Nat.Coprime` spelled out as `Int.gcd (n : ℤ) m = 1`. -/
theorem exercise_7_2_3_zmod_isUnit_iff_coprime (m n : ℕ) :
    IsUnit (n : ZMod m) ↔ Int.gcd (n : ℤ) m = 1 :=
  sorry

end Ch7

end

-- Canonical mathlib owners and source-facing bridges reused by Exercise 7.2.3.
#check @CharP
#check @CharP.intCast_eq_zero_iff
#check @CharP.cast_eq_zero_iff
#check @ringChar
#check @ringChar.eq_iff
#check @ringChar.spec
#check @IsUnit
#check @ZMod.isUnit_iff_coprime
#check @ZMod.charP
#check @Int.gcd
#check @Int.gcd_def
#check @Nat.Coprime
#check @Nat.Coprime.gcd_eq_one
#check @Ch7.IsZeroDivisor
#check @Ch7.exercise_7_2_3_intCast_isUnit_of_gcd_eq_one
#check @Ch7.exercise_7_2_3_intCast_isZeroDivisor_of_gcd
#check @Ch7.exercise_7_2_3_intCast_eq_zero_iff_dvd
#check @Ch7.exercise_7_2_3_intCast_ne_zero_of_not_dvd
#check @Ch7.exercise_7_2_3_intCast_isUnit_iff_coprime
#check @Ch7.exercise_7_2_3_zmod_isUnit_iff_coprime
