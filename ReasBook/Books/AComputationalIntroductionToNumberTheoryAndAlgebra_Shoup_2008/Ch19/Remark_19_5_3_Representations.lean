/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Finiteness

/-!
# The standard representations of a finite field of characteristic `p` (`Remark 19.5.3`, clause 1)

Shoup, opening of §20 "Algorithms for finite fields", observes that "the *standard* ways of
representing `F` as either `Z_p` (if `w = 1`), or as the ring of polynomials modulo an irreducible
polynomial over `Z_p` of degree `w` (if `w > 1`), satisfy the above requirements". Here `F` is a
finite field of characteristic `p` and cardinality `q = p ^ w`, and "the above requirements" are the
standing §20 computation model of `Remark 19.5.1`.

The source names two *specific* representations, so this module records the concrete mathematics of
each branch using the canonical mathlib owners, rather than a bespoke representation type:

* the `w = 1` branch is mathlib's `ZMod p`, a field when `Fact p.Prime`, of cardinality `p = p ^ 1`;
* the `w > 1` branch is mathlib's `AdjoinRoot f = (ZMod p)[X] ⧸ span {f}`, a field when
  `Fact (Irreducible f)`, of cardinality `p ^ w` when `f` is monic irreducible of degree `w`.

The two cardinality bridges here — `natCard_zmod` and `natCard_adjoinRoot` — are the reusable
primitives; the spec bundle `card_eq_pow_iff_branches` ties both branches to the single cardinality
model `q = p ^ w` of the §20 setup. The source-facing labeled entry lives in
`Ch19/Remark_19_5_3.lean`.

## Translation

* "`Z_p`" is mathlib's `ZMod p`; the `Fact p.Prime` side condition is the field instance
  `ZMod.instField`, and `Nat.card_zmod` gives `Nat.card (ZMod p) = p = p ^ 1`.
* "the ring of polynomials modulo an irreducible polynomial over `Z_p` of degree `w`" is mathlib's
  `AdjoinRoot f = (ZMod p)[X] ⧸ Ideal.span {f}`; the side conditions `f.Monic`,
  `Fact (Irreducible f)` and `f.natDegree = w` make it a finite field of cardinality `p ^ w`, via
  `finrank_quotient_span_eq_natDegree` and `Module.card_eq_pow_finrank`.
* The `w = 1` and `w > 1` branches are kept as independent atomic statements with their own
  typeclass binders, so no ambient-field switching instance is needed.
-/

public section

namespace Ch19

/-- Clause (1), `w = 1` branch of `Remark 19.5.3`: the standard representation of a
characteristic-`p` finite field of cardinality `p = p ^ 1` is mathlib's `ZMod p`. Under
`Fact p.Prime`, `ZMod p` is a
field of characteristic `p` and cardinality `Nat.card (ZMod p) = p`, so it realizes the §20 model's
`q = p ^ w` with `w = 1`. -/
theorem natCard_zmod (p : ℕ) [Fact p.Prime] : Nat.card (ZMod p) = p ^ 1 :=
  sorry

/-- Clause (1), `w > 1` branch of `Remark 19.5.3`: the standard representation of a
characteristic-`p` finite field of cardinality `p ^ w` is `AdjoinRoot f = (ZMod p)[X] ⧸ span {f}`
for a monic
irreducible `f` of degree `w`. Under `Fact (Irreducible f)`, `AdjoinRoot f` is a field of
characteristic `p`, and `finrank_quotient_span_eq_natDegree` together with
`Module.card_eq_pow_finrank` gives `Nat.card (AdjoinRoot f) = p ^ w`, so it realizes the §20 model's
`q = p ^ w`. -/
theorem natCard_adjoinRoot (p w : ℕ) (f : Polynomial (ZMod p)) [Fact p.Prime]
    [Fact (Irreducible f)]
    (hmonic : f.Monic) (hdeg : f.natDegree = w) :
    Nat.card (AdjoinRoot f) = p ^ w :=
  sorry

/-- Spec bundle tying both standard-representation branches of `Remark 19.5.3` to the single
cardinality model `q = p ^ w` of the §20 setup: the `w = 1` branch `ZMod p` has cardinality `p ^ 1`,
and the `w > 1` branch `AdjoinRoot f` for monic irreducible `f` of degree `w` has cardinality
`p ^ w`. Together these expose clause (1) as the assertion that both named representations carry the
source's cardinality `q = p ^ w`. -/
theorem card_eq_pow_iff_branches (p w : ℕ) (f : Polynomial (ZMod p)) [Fact p.Prime]
    [Fact (Irreducible f)] (hmonic : f.Monic) (hdeg : f.natDegree = w) :
    Nat.card (ZMod p) = p ^ 1 ∧ Nat.card (AdjoinRoot f) = p ^ w :=
  sorry

end Ch19

-- Canonical anchors behind clause (1): the two standard-representation owners and their
-- field/cardinality facts.
#check @ZMod
#check @ZMod.card
#check @Nat.card_zmod
#check @AdjoinRoot
#check @AdjoinRoot.instField
#check @finrank_quotient_span_eq_natDegree
#check @Module.card_eq_pow_finrank

end
