/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.NegOne
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidueNegOne

/-!
# Remark 2.10.2: a non-square yields an explicit square root of `-1` modulo `p`

Source (Shoup, §2.8.4 "Square roots of `-1` modulo `p`"): in fact, when `p ≡ 1 (mod 4)`, any
non-square in `Z_p^*` yields a square root of `-1` modulo `p`. This is the informal preamble to
the companion Theorem 2.32: for a prime `p` with `p ≡ 1 (mod 4)` and `γ ∈ Z_p^* \ (Z_p^*)²`, the
element `β := γ ^ ((p - 1) / 4)` satisfies `β ^ 2 = -1`; the proof is the Euler-criterion
calculation `β ^ 2 = γ ^ ((p - 1) / 2) = -1`.

Translation dictionary used below: the residue ring `Z_p` is `ZMod p`, its unit group `Z_p^*` is
`(ZMod p)ˣ`, and "`γ` is a non-square" is the canonical mathlib predicate `¬ IsSquare γ`, read on
the residue ring through the coercion `↑γ`. The congruence `p ≡ 1 (mod 4)` is the explicit
hypothesis `p % 4 = 1`, matching the local convention of the sibling item `Remark_2_10_4.lean`.
Primality is carried as the canonical instance `[Fact p.Prime]`, which supplies `Field (ZMod p)`,
`NeZero p` and the finite-field structure used by the surrounding `ZMod` quadratic-residue API.

The hypothesis `p % 4 = 1` already forces `p ≠ 2`, so no separate oddness assumption is needed: for
a prime `p` with `p % 4 = 1` the exponent `(p - 1) / 4` is a genuine natural number and the source's
"any non-square yields a square root of `-1`" content splits into the explicit witness identity
`(γ ^ ((p - 1) / 4)) ^ 2 = -1` and the existence statement `IsSquare (-1 : ZMod p)`. Both are
stated below, together with the unit-level companion matching the source's `γ ∈ Z_p^*` and the
small modulus-form bridge used to connect `p % 4 = 1` with the `p % 4 ≠ 3` form of the canonical
owner `ZMod.exists_sq_eq_neg_one_iff`.
-/

public section

namespace ZMod

#check @ZMod.nonsquare_pow_div_four_sq_eq_neg_one

/-- Remark 2.10.2 (2): if `p` is a prime with `p ≡ 1 (mod 4)`, then `-1` is a square modulo `p`, so
some square root of `-1` exists; this is the "yields a square root of `-1` modulo `p`" reading of
the remark, realized through the canonical owner `ZMod.exists_sq_eq_neg_one_iff`. -/
theorem nonsquare_pow_div_four_isSquare_neg_one {p : ℕ} [Fact p.Prime] {γ : ZMod p}
    (hp4 : p % 4 = 1) (hγ : ¬ IsSquare γ) : IsSquare (-1 : ZMod p) :=
  sorry

#check @ZMod.modFourEqOne_iff_modFourNeThree

/-- Unit-level companion of Remark 2.10.2: for a prime `p` with `p ≡ 1 (mod 4)` and a non-square
unit `γ ∈ Z_p^*`, the residue ring element `γ ^ ((p - 1) / 4)` squares to `-1`. This is the exact
form of the source, where `γ` is taken in `Z_p^*`. -/
theorem nonsquare_pow_div_four_sq_eq_neg_one_unit {p : ℕ} [Fact p.Prime] {γ : (ZMod p)ˣ}
    (hp4 : p % 4 = 1) (hγ : ¬ IsSquare (γ : ZMod p)) :
    (((γ : ZMod p) ^ ((p - 1) / 4)) ^ 2) = -1 :=
  sorry

end ZMod

/-! Canonical owners and tools cited by the surrounding source, recorded for reuse:

* `ZMod.euler_criterion` — Euler's criterion, the instrument used in the source's calculation
  `β ^ 2 = γ ^ ((p - 1) / 2) = -1`.
* `ZMod.euler_criterion_units` — the unit-level form of Euler's criterion.
* `ZMod.pow_div_two_eq_neg_one_or_one` — the dichotomy `a ^ (p / 2) = 1 ∨ a ^ (p / 2) = -1`.
* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`.
* `FiniteField.pow_card_sub_one_eq_one` — `γ ^ (p - 1) = 1`, behind the Euler-criterion step. -/

#check ZMod.euler_criterion
#check ZMod.euler_criterion_units
#check ZMod.pow_div_two_eq_neg_one_or_one
#check ZMod.exists_sq_eq_neg_one_iff
#check FiniteField.pow_card_sub_one_eq_one
