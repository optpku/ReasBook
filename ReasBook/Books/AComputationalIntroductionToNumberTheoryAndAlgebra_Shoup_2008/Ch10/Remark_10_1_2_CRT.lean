/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# The CRT unit-group decomposition of `ZMod n` (source §10.2, Remark 10.1.2)

This module owns the reusable unit-group half of the Chinese remainder theorem for `ZMod n`
(Shoup §7.5, recalled in Remark 10.1.2). For a non-zero `n` with prime factorization
`n = ∏ p ∈ n.primeFactors, p ^ n.factorization p`, restricting the ring isomorphism
`ZMod.equivPi n hn : ZMod n ≃+* Π p, ZMod (p ^ n.factorization p)` to units gives a group
isomorphism

`ZMod.unitsEquivPi hn : (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ`.

It is built concretely from `Units.mapEquiv` and the product-of-units equivalence
`MulEquiv.piUnits`; no `Classical.choice` or `Nonempty` witnesses are used. The composite is
never meant to be unfolded: the specification lemma `ZMod.unitsEquivPi_apply` recovers the
representative description `[a]ₙ ↦ ([a]_{p ^ e})_p` of the source, and `isUnit_iff_unitsEquivPi`
is the ring-level membership bridge. Only these `Prop`-valued specifications are deferred; the
isomorphism itself is explicit data.
-/

public section

namespace ZMod

variable {n : ℕ}

/-- The unit-group CRT isomorphism: restricting the Chinese remainder ring isomorphism to units
yields the group isomorphism `(ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ`.
It is the canonical composite of `Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv` with the
product-of-units equivalence `MulEquiv.piUnits`. -/
noncomputable def unitsEquivPi (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ (n.factorization p)))ˣ :=
  (Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

/-- Specification of `ZMod.unitsEquivPi` on representatives, matching the source formula
`[a]ₙ ↦ ([a]_{p₁ ^ e₁}, …, [a]_{p_r ^ e_r})`: for a unit `u` and a prime factor `p`, the `p`-th
component of `ZMod.unitsEquivPi hn u` is the image of `u` under the canonical cast
`ZMod n → ZMod (p ^ n.factorization p)`. -/
theorem unitsEquivPi_apply (hn : n ≠ 0) (u : (ZMod n)ˣ) (p : n.primeFactors) :
    ((ZMod.unitsEquivPi hn u p : ZMod (p ^ (n.factorization p)))) =
      (ZMod.equivPi n hn (u : ZMod n)) p :=
  sorry

/-- Membership bridge for the CRT decomposition: a residue `a : ZMod n` is a unit if and only if
every one of its prime-power components `ZMod.equivPi n hn a p` is a unit, i.e. the source's
`α ∈ Zₙ* ↔ α ∈ Z_{p₁ ^ e₁}* × ⋯ × Z_{p_r ^ e_r}*`. -/
theorem isUnit_iff_unitsEquivPi (hn : n ≠ 0) (a : ZMod n) :
    IsUnit a ↔ ∀ p : n.primeFactors, IsUnit (ZMod.equivPi n hn a p) :=
  sorry

end ZMod
