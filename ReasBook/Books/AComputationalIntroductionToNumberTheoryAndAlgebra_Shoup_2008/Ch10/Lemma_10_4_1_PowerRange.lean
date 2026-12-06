/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The `t`-power map range on `(ZMod n)ˣ`

Source (Shoup, Lemma 10.4.1): for `n = p * q` with `p`, `q` distinct primes congruent to `3` mod
`4`, `ρ` denotes the `t`-power map on `ZMod n`-units `(ZMod n)ˣ`, and `Im ρ = (Z*_n)^t` is its
image.

This module owns the reusable primitive behind that image: `Ch10.tPowerRange n t`, the image
subgroup of `(ZMod n)ˣ` under the canonical power-map monoid homomorphism `powMonoidHom t`,
together with its membership characterization and cardinality companion. It is a real bounded
carrier over the concrete group `(ZMod n)ˣ` built from `MonoidHom.range`; no data is hidden behind
an anonymous subtype or a `Classical.choice` witness. This is the range-dual of
`Ch10.tPowerPreimage` in `Ch10/Proposition_10_4_1_PowerMap.lean`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- The source's `Im ρ = (Z*_n)^t`: the image of `(ZMod n)ˣ` under the `t`-power map
`ρ = powMonoidHom t`. Concretely `tPowerRange n t = (powMonoidHom t).range`, a subgroup of
`(ZMod n)ˣ`. -/
def tPowerRange (n t : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom t).range

/-- Membership spec for `Ch10.tPowerRange`: a unit `x` lies in the `t`-power image `(Z*_n)^t`
exactly when it is a `t`-th power of some unit `y`. -/
theorem tPowerRange_mem_iff (n t : ℕ) (x : (ZMod n)ˣ) :
    x ∈ tPowerRange n t ↔ ∃ y : (ZMod n)ˣ, y ^ t = x :=
  sorry

/-- Cardinality of the `t`-power image in a finite cyclic group: for `(ZMod p)ˣ` with `p` prime,
the image of the `t`-power map has order `Nat.card (ZMod p)ˣ / (Nat.card (ZMod p)ˣ).gcd t`. This is
the `G`-range analogue of `IsCyclic.card_powMonoidHom_range`. -/
theorem card_tPowerRange (p t : ℕ) [Finite (ZMod p)ˣ] :
    Nat.card (tPowerRange p t) = Nat.card (ZMod p)ˣ / (Nat.card (ZMod p)ˣ).gcd t :=
  sorry

end Ch10
