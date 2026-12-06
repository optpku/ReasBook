/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.NegOne

/-!
# Theorem 2.10.2: a non-square yields the explicit square root `γ ^ ((p - 1) / 4)` of `-1`

Source (Shoup, Theorem 2.32, §2.8.4 "Square roots of `-1` modulo `p`"): let `p` be a prime with
`p ≡ 1 (mod 4)`, let `γ ∈ Z_p^* \ (Z_p^*)²` be a non-square unit, and put
`β := γ ^ ((p - 1) / 4)`. Then `β ^ 2 = -1` modulo `p`.

The source proof is the Euler-criterion calculation `β ^ 2 = γ ^ ((p - 1) / 2) = -1`.

Translation dictionary used below: the residue ring `Z_p` is `ZMod p`; the unit group `Z_p^*` is
`(ZMod p)ˣ`; "`γ` is a non-square" is the canonical mathlib predicate `¬ IsSquare γ`, read on the
residue ring (and through the coercion `↑γ` on the unit group); the congruence `p ≡ 1 (mod 4)` is
the explicit residue condition `p % 4 = 1`, which already forces `p ≠ 2`, so no separate oddness
hypothesis is needed. Primality is carried as the canonical instance `[Fact p.Prime]`, which
supplies `Field (ZMod p)` and `NeZero p`.

The source constructs `β := γ ^ ((p - 1) / 4)` explicitly, so the conclusion is stated as the direct
identity `(γ ^ ((p - 1) / 4)) ^ 2 = -1` rather than through an existential witness. The unit-carrier
and residuosity readings of the same source passage live in the sibling item `Remark_2_10_2.lean`,
so this item keeps exactly one labeled entry, a typed check of the shared owner.
-/

/-
Theorem 2.10.2: for a prime `p ≡ 1 (mod 4)` and a non-square `γ : ZMod p`, the element
`β := γ ^ ((p - 1) / 4)` satisfies `β ^ 2 = -1`, a square root of `-1` modulo `p`.
-/
#check (ZMod.nonsquare_pow_div_four_sq_eq_neg_one :
  ∀ {p : ℕ} [Fact p.Prime] {γ : ZMod p}, p % 4 = 1 → ¬ IsSquare γ →
    (γ ^ ((p - 1) / 4)) ^ 2 = -1)

/-! Canonical owners and tools cited by this source item, recorded for reuse:

* `ZMod.euler_criterion` — Euler's criterion, the instrument behind `β ^ 2 = γ ^ ((p - 1) / 2)`.
* `ZMod.euler_criterion_units` — the unit-level form of Euler's criterion.
* `ZMod.pow_div_two_eq_neg_one_or_one` — the dichotomy `a ^ (p / 2) = 1 ∨ a ^ (p / 2) = -1`.
* `ZMod.exists_sq_eq_neg_one_iff` — the residuosity criterion
  `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`. -/

#check ZMod.euler_criterion
#check ZMod.euler_criterion_units
#check ZMod.pow_div_two_eq_neg_one_or_one
#check ZMod.exists_sq_eq_neg_one_iff
