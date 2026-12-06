/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Wilson
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exercise 2.10.5: the half-factorial squares to `-1` modulo a prime `p ≡ 1 (mod 4)`

Source (Shoup, Exercise 2.37, §2.8.4 "Square roots of `-1` modulo `p`"): let `p` be a prime with
`p ≡ 1 (mod 4)`, and `b := ((p - 1) / 2)!`. Show that `b ^ 2 ≡ -1 (mod p)`.

Translation dictionary used below: the residue ring `Z_p` is `ZMod p`, the congruence
`b ^ 2 ≡ -1 (mod p)` is the residue-ring equality `(((p - 1) / 2)! : ZMod p) ^ 2 = -1`, and the
source's `p ≡ 1 (mod 4)` is the explicit hypothesis `p % 4 = 1`, matching the local convention of
the sibling `Remark_2_10_2.lean`. Primality is carried as the canonical instance `[Fact p.Prime]`,
which supplies `Field (ZMod p)` and `NeZero p` and is the ambient structure used by the surrounding
`ZMod` API (`ZMod.wilsons_lemma`, `ZMod.exists_sq_eq_neg_one_iff`).

The source's reflection step splits `(p - 1)!` into `1 · … · ((p - 1) / 2)` and the reflected
factors `p - i ≡ -i`, with `(p - 1) / 2` sign changes; since `p % 4 = 1` forces `(p - 1) / 2` even,
that sign product is `1`, so `b ^ 2 ≡ -1` follows from Wilson's congruence `(p - 1)! ≡ -1`. The
hypothesis `p % 4 = 1` already forces `p ≠ 2`, so no separate oddness assumption is needed. Note
that `(((p - 1) / 2)! : ZMod p) = ∏ x ∈ Ico 1 ((p + 1) / 2), (x : ZMod p)` holds because
`(p + 1) / 2 = (p - 1) / 2 + 1`.

The canonical owners reused below are `ZMod.wilsons_lemma` / `ZMod.prod_Ico_one_prime` (Wilson's
congruence in factorial and product form), `ZMod.exists_sq_eq_neg_one_iff` (the converse direction),
and `Even.neg_one_pow` / `Odd.neg_one_pow` (the reflection-sign calculus); their signatures are
`[Fact p.Prime]`-scoped and match the ambient structure chosen here. The labeled theorem
`ZMod.halfFactorial_sq_eq_neg_one` is the main owner of the congruence; the source's integer
phrasing is recovered by the `Int.ModEq` and integer-factorial companions.
-/

public section

open Finset Nat
open scoped Nat

namespace ZMod

/-- Exercise 2.10.5: for a prime `p` with `p ≡ 1 (mod 4)` and `b := ((p - 1) / 2)!`, the
congruence `b ^ 2 ≡ -1 (mod p)` (Shoup, Exercise 2.37, §2.8.4), rendered as the residue-ring
identity `(((p - 1) / 2)! : ZMod p) ^ 2 = -1`. The witness `b` is the explicit concrete factorial
`((p - 1) / 2)!`, supplied by Wilson's congruence `ZMod.wilsons_lemma` split at `(p + 1) / 2` and
matched through the reflection signs `p - i ≡ -i`. -/
theorem halfFactorial_sq_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 :=
  sorry

/-- Integer reading of the witness `b := ((p - 1) / 2)!`, cast
from `ℤ` into `ZMod p`. This companion keeps the source-level `Int` factorial explicit and links it
to the main residue-ring identity via `Int.natCast_factorial`. -/
theorem half_factorial_sq_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ((((p - 1) / 2).factorial : ℤ) : ZMod p) ^ 2 = -1 :=
  sorry

/-- Product-form reading of the witness, `b = ∏ x ∈ Ico 1 ((p + 1) / 2),
(x : ZMod p)`, satisfying the same congruence. This makes the half-product split of Wilson's
product `ZMod.prod_Ico_one_prime` explicit (no hidden existential). -/
theorem halfFactorial_prod_sq_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∏ x ∈ Finset.Ico 1 ((p + 1) / 2), (x : ZMod p)) ^ 2 = -1 :=
  sorry

/-- Source-literal congruence `b ^ 2 ≡ -1 (mod p)` with
`b := ((p - 1) / 2)!`, rendered as the `Int.ModEq` statement
`((((p - 1) / 2)! : ℤ) ^ 2) ≡ -1 (mod p)`. A small bridge from the residue-ring owner, intended for
later integer-congruence consumers. -/
theorem halfFactorial_intCast_sq_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    Int.ModEq (p : ℤ) ((((p - 1) / 2).factorial : ℤ) ^ 2) (-1) :=
  sorry

/-- Consequence of the half-factorial congruence: it exhibits an actual square root of `-1`
modulo `p`, so the hypothesis `p % 4 = 1` yields `IsSquare (-1 : ZMod p)`. A thin consequence of
the main identity, recorded as a companion but not as the main entry (it is strictly weaker and
already covered by `ZMod.exists_sq_eq_neg_one_iff`). -/
theorem isSquare_neg_one_of_half_factorial {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    IsSquare (-1 : ZMod p) :=
  sorry

/-- Converse direction — if `-1` is a square modulo the prime `p`, then
`p ≡ 1 (mod 4)`, i.e. `p % 4 = 1`. Bridge composing the canonical owner
`ZMod.exists_sq_eq_neg_one_iff` with the residue form `p % 4 ≠ 3`. -/
theorem mod_four_eq_one_of_exists_sq_eq_neg_one {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h : IsSquare (-1 : ZMod p)) : p % 4 = 1 :=
  sorry

/-- Bridge showing the two residue conditions for a prime `p` are equivalent: the source's
`p ≡ 1 (mod 4)` phrasing and the `p % 4 ≠ 3` form of the canonical owner
`ZMod.exists_sq_eq_neg_one_iff`; combined with the converse companion this gives the full
biconditional `p % 4 = 1 ↔ IsSquare (-1 : ZMod p)`. -/
theorem mod_four_eq_one_iff_mod_four_ne_three {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    p % 4 = 1 ↔ p % 4 ≠ 3 :=
  sorry

/-- Parity side condition behind the reflection-sign step: `(p - 1) / 2` is even when
`p ≡ 1 (mod 4)`; this is exactly the exponent whose `(-1)`-sign power is `1` by
`Even.neg_one_pow`. -/
theorem even_half_sub_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    Even ((p - 1) / 2) :=
  sorry

/-- Complementary residue case delimiting the scope of the main statement: for a prime
`p ≡ 3 (mod 4)` the half-factorial instead squares to `+1`. -/
theorem half_factorial_sq_eq_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = 1 :=
  sorry

/-- Residue normal-form consequence, i.e. `p % 4 ≠ 3` (equivalently `¬ (p ≡ 3 (mod 4))`)
from `p ≡ 1 (mod 4)`; the forward half of the residue bridge used by the converse. -/
theorem mod_four_ne_three_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) : p % 4 ≠ 3 :=
  sorry

end ZMod

/-! Canonical owners and tools cited by this exercise, recorded for reuse:

* `ZMod.wilsons_lemma` — `((p - 1)! : ZMod p) = -1` for `[Fact p.Prime]`, Wilson's congruence.
* `ZMod.prod_Ico_one_prime` — `∏ x ∈ Ico 1 p, (x : ZMod p) = -1`, the product form.
* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`, the converse owner.
* `Finset.prod_Ico_succ_top` — the split of the Wilson product at `(p + 1) / 2`.
* `Finset.prod_Ico_id_eq_factorial` — `∏ x ∈ Ico 1 (n + 1), x = n !`, the half-product/factorial
  identification.
* `Even.neg_one_pow` — `(-1) ^ n = 1` for even `n`, the reflection-sign instrument. -/

#check ZMod.wilsons_lemma
#check ZMod.prod_Ico_one_prime
#check ZMod.exists_sq_eq_neg_one_iff
#check Finset.prod_Ico_succ_top
#check Finset.prod_Ico_id_eq_factorial
#check Even.neg_one_pow
