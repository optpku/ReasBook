/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.ModEqBasic

public section

/-!
# Definition 2.2.1: congruence modulo `n`

Definition 2.2.1: let `n` be a positive integer and let `a, b : ℤ`. Then `a` is *congruent to*
`b` *modulo* `n`, written `a ≡ b (mod n)`, when `n ∣ (a - b)`; the negation `n ∤ (a - b)` is
written `a ≢ b (mod n)`. Equivalently, `a ≡ b (mod n)` if and only if `a = b + n * y` for some
`y : ℤ`; in this case `n` is the *modulus* of the congruence.

This is exactly the canonical mathlib notion `Int.ModEq n a b`, the unbundled relation
`ℤ → ℤ → Prop` defined by `a % n = b % n` and written `a ≡ b [ZMOD n]`. Mathlib owns the
two equivalent characterizations of the source: `Int.modEq_iff_dvd` (the divisibility form) and
`Int.modEq_iff_add_fac` (the additive-witness form), together with the symmetry
`Int.modEq_comm`, the divisibility dictionary `Int.modEq_zero_iff_dvd`, the `ℕ`-modulus bridge
`Int.natCast_modEq_iff`, and the residue-ring view `ZMod.intCast_eq_intCast_iff`. Accordingly no
new relation is introduced: the labeled entry below records this canonical reuse by direct
`#check`s, and the source-oriented readings are owned by the shared module
`ReasLib.NumberTheory.Congruence.ModEqBasic`, which provides
`Int.ModEq.modEq_iff_dvd_sub`, `Int.ModEq.modEq_iff_eq_add_mul`, `Int.ModEq.not_modEq_iff`, and
`Int.ModEq.not_modEq_zero_iff_not_dvd`. Note that the source reads its two clauses as
`n ∣ (a - b)` and `a = b + n * y`, while mathlib orients them as `n ∣ b - a` and
`b = a + n * t`; the two readings agree by `dvd_sub_comm` and additive rearrangement, and the
examples below exercise the source orientation directly.
-/

/- Definition 2.2.1: `a` is congruent to `b` modulo `n` when `n ∣ (a - b)`, written
`a ≡ b (mod n)`; otherwise `a ≢ b (mod n)`. Equivalently `a ≡ b (mod n)` iff
`a = b + n * y` for some `y : ℤ`. The canonical owner is `Int.ModEq n a b` with
notation `a ≡ b [ZMOD n]`; the equivalent characterizations are the existing lemmas checked
below, and the negative spelling is `Int.ModEq.not_modEq_iff`. -/
#check Int.ModEq
#check Int.modEq_iff_dvd
#check Int.modEq_iff_add_fac
#check Int.modEq_comm
#check Int.modEq_zero_iff_dvd
#check Int.natCast_modEq_iff
#check ZMod.intCast_eq_intCast_iff
#check Int.ModEq.not_modEq_iff
#check Int.ModEq.not_modEq_zero_iff_not_dvd

/-- The divisibility characterization in the canonical orientation `n ∣ b - a`, from
`Int.modEq_iff_dvd`. -/
example {a b n : ℤ} : a ≡ b [ZMOD n] ↔ n ∣ b - a :=
  Int.modEq_iff_dvd

/-- The source's divisibility clause `n ∣ (a - b)` on a concrete congruence, from
`Int.ModEq.modEq_iff_dvd_sub`. -/
example : (10 : ℤ) ≡ 3 [ZMOD 7] ↔ (7 : ℤ) ∣ 10 - 3 :=
  Int.ModEq.modEq_iff_dvd_sub

/-- The source's additive-witness clause `a = b + n * y` on a concrete congruence, from
`Int.ModEq.modEq_iff_eq_add_mul`. -/
example : (10 : ℤ) ≡ 3 [ZMOD 7] ↔ ∃ y : ℤ, (10 : ℤ) = 3 + 7 * y :=
  Int.ModEq.modEq_iff_eq_add_mul

/-- The negative spelling `a ≢ b (mod n)`, i.e. `¬ a ≡ b [ZMOD n]`, is non-divisibility,
as recorded by the dictionary `Int.ModEq.not_modEq_iff`. -/
example {a b n : ℤ} : ¬ a ≡ b [ZMOD n] ↔ ¬ n ∣ b - a :=
  Int.ModEq.not_modEq_iff
