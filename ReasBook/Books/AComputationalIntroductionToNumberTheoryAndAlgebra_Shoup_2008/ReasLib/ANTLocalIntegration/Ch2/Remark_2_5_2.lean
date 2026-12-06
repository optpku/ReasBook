/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Remark 2.5.2: manipulation of residue classes and the failure of cancellation

Closing summary of Section 2.5 (Shoup, p. 29): algebraic expressions involving residue classes may
be manipulated in much the same way as expressions involving ordinary numbers. Extra complications
arise only because, when `n` is composite, some non-zero elements of `Z_n` do not have
multiplicative inverses, and the usual cancellation law does not apply for such elements.

Translation dictionary: the source's residue ring `Z_n` is `ZMod n`, its unit group `Z_n^*` is
`(ZMod n)ˣ`, "having a multiplicative inverse" is `IsUnit`, and the source's `[a]` is the coercion
`(a : ZMod n)` of a natural number, with `n` acting as the modulus. The source's surrounding setup
(Section 2.5) fixes a positive modulus `n`; that positivity is carried as the explicit `n ≠ 0`
hypothesis of the composite-modulus statements, and the source's "`n` is composite" is rendered as
`¬ Nat.Prime n` together with `n ≠ 0` and `n ≠ 1`.

Clause-group 1 ("manipulated like ordinary numbers") needs no new alias: `ZMod n` is a
commutative ring, so its algebraic manipulation laws are the canonical mathlib owners, recorded in
the shared `#check` block that precedes the declarations below (batch `(1)` reuse entries); the
source's own worked illustration of the convention `[1] = 1`, namely
`(α + 1)(α - 1) = α ^ 2 - 1`, is the labeled clause `(1)` declaration `ZMod.mul_sub_one_eq`.

Clause-group 2 ("extra complications") is source-faithful new mathematics with no packaged mathlib
owner. It splits into the existence of a non-zero non-unit when the modulus is composite
(`ZMod.exists_nonunit_ne_zero_of_not_prime`, batch `(2)`), the failure of cancellation by a non-unit
(`ZMod.not_cancel_of_not_unit` and its literal `∀`-refutation
`ZMod.not_forall_mul_cancel_of_not_unit`, batch `(3)`), the source's own counterexample for a
composite modulus, with `α := [a]`, `β := [n / gcd(a, n)]`, `γ := [0]`, stated as the pair existence
`ZMod.exists_counterexample_of_not_prime` (batch `(4)`), and the contrasted positive direction, in
which a unit `α ∈ Z_n^*` does cancel (`ZMod.Units.units_cancel_iff`, batch `(5)`).
-/

-- Counted reuse block, batch `(1)` of Remark 2.5.2 (1): canonical mathlib owners of the "residue
-- classes may be manipulated like ordinary numbers" claim — `ZMod n` is a commutative ring, so the
-- ordinary ring manipulation laws apply verbatim; no new alias is introduced.
#check @sq_sub_sq
#check @mul_add
#check @sub_mul

-- Counted reuse block, batch `(2)` of Remark 2.5.2 (2)-(4): canonical mathlib owners bridging the
-- source's "non-zero elements without multiplicative inverses" and the composite-modulus
-- counterexample.
#check @ZMod.isUnit_iff_coprime
#check @Nat.minFac_dvd
#check @Nat.minFac_prime
#check @Nat.not_prime_iff_minFac_lt

-- Counted reuse block, batch `(3)` of Remark 2.5.2 (5): canonical owner of the valid cancellation
-- direction for units.
#check @IsUnit.mul_right_inj

public section

namespace ZMod

/-- Remark 2.5.2 (1): the residue-class expression `(α + 1)(α - 1)` evaluates to `α ^ 2 - 1`, the
source's worked illustration that algebraic expressions involving residue classes may be
manipulated in much the same way as expressions involving ordinary numbers, with the symbol `1`
read as the residue class `[1]`. -/
theorem mul_sub_one_eq {n : ℕ} (α : ZMod n) : (α + 1) * (α - 1) = α ^ 2 - 1 :=
  sorry

/-- Remark 2.5.2 (2): if `n` is composite, i.e. `n` is neither `0`, nor `1`, nor
prime, then some non-zero element `a : ZMod n` has no multiplicative inverse. The witness is a
prime divisor `p` of `n`; then `a := p` is non-zero and `¬ IsUnit a` because
`gcd(p, n) = p ≠ 1` (`ZMod.isUnit_iff_coprime`). -/
theorem exists_nonunit_ne_zero_of_not_prime (n : ℕ) (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hcomp : ¬ Nat.Prime n) : ∃ a : ZMod n, a ≠ 0 ∧ ¬ IsUnit a :=
  sorry

/-- Remark 2.5.2 (3): for a non-unit `α : ZMod n`, the usual cancellation law
`α * β = α * γ → β = γ` does not apply; that is, cancellation by `α` is refuted by some pair
`β ≠ γ` with `α * β = α * γ` (the source's `β := [n / gcd(a, n)]` and `γ := [0]`). -/
theorem not_cancel_of_not_unit {n : ℕ} [NeZero n] (α : ZMod n) (hα : ¬ IsUnit α) :
    ∃ β γ : ZMod n, α * β = α * γ ∧ β ≠ γ :=
  sorry

/-- Remark 2.5.2 (4): for composite `n` the source's counterexample is realized by residue classes
`α := [a]`, `β := [n / gcd(a, n)]`, `γ := [0]` for some representative `a`; concretely, with
`a := Nat.minFac n` one has `α * β = α * γ` and `β ≠ γ`, i.e. `([a] * [n / gcd(a, n)] = [a] * [0]`
with `[n / gcd(a, n)] ≠ [0]`. -/
theorem exists_counterexample_of_not_prime (n : ℕ) (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hcomp : ¬ Nat.Prime n) :
    ∃ α β γ : ZMod n, α ≠ 0 ∧ ¬ IsUnit α ∧ α * β = α * γ ∧ β ≠ γ :=
  sorry

/-- The literal `∀`-refutation of the cancellation law, derived from `not_cancel_of_not_unit`: for a
non-unit `α : ZMod n` there are `β γ` with `α * β = α * γ` and `β ≠ γ`, so the cancellation law
`α * β = α * γ → β = γ` fails for `α`. This is a bridge packaging the pair form of
`not_cancel_of_not_unit` as an explicit refutation of the source's universal statement, matching the
source's stress that `α ∈ Z_n^*` is needed; it is not a separate source clause. -/
theorem not_forall_mul_cancel_of_not_unit {n : ℕ} [NeZero n] (α : ZMod n) (hα : ¬ IsUnit α) :
    ¬ ∀ β γ : ZMod n, α * β = α * γ → β = γ :=
  sorry

end ZMod

namespace ZMod.Units

/-- Remark 2.5.2 (5): contrasted positive direction: if `α` is a unit, i.e. `α ∈ Z_n^*`, then
cancellation by `α` is valid, `α * β = α * γ ↔ β = γ`. This is the source's valid direction —
"we stress the requirement that `α ∈ Z_n^*`" — recorded here so the remark is not misread as
unconditional failure of cancellation; it is exactly `IsUnit.mul_right_inj`. -/
theorem units_cancel_iff {n : ℕ} (α : (ZMod n)ˣ) (β γ : ZMod n) :
    α * β = α * γ ↔ β = γ :=
  IsUnit.mul_right_inj α.isUnit

end ZMod.Units

end
