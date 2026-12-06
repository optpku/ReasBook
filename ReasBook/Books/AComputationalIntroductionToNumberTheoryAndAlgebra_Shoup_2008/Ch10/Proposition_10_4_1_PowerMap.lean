/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The `t`-power map preimage of `{±1}` on `(ZMod n)ˣ`

Source (Shoup, Proposition 10.4.1): for `n = p * q` with `p`, `q` distinct primes congruent to
`3` mod `4`, `ρ` denotes the `t`-power map on `ZMod n`-units `(ZMod n)ˣ` and
`G := ρ⁻¹({±1})`.

This module owns the reusable primitive behind that construction: `Ch10.tPowerPreimage n t`, the
preimage subgroup of the two-element group `{±1} = Subgroup.zpowers (-1)` under the canonical
power-map monoid homomorphism `powMonoidHom t`. It is a real bounded carrier over the concrete
group `(ZMod n)ˣ` built from `Subgroup.comap`; no data is hidden behind an anonymous subtype or a
choice witness. The membership characterization is the companion `tPowerPreimage_mem_iff`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- The source's `G := ρ⁻¹({±1})`: the preimage under the `t`-power map `ρ = powMonoidHom t` on
`(ZMod n)ˣ` of the two-element subgroup `{±1} = Subgroup.zpowers (-1)`. Concretely
`tPowerPreimage n t = (Subgroup.zpowers (-1)).comap (powMonoidHom t)`, a subgroup of `(ZMod n)ˣ`. -/
def tPowerPreimage (n t : ℕ) : Subgroup (ZMod n)ˣ :=
  Subgroup.comap (powMonoidHom t) (Subgroup.zpowers (-1))

/-- Membership spec for `Ch10.tPowerPreimage`: a unit `x` lies in the `t`-power-map preimage of
`{±1}` exactly when its `t`-th power is `1` or `-1`. -/
theorem tPowerPreimage_mem_iff (n t : ℕ) (x : (ZMod n)ˣ) :
    x ∈ tPowerPreimage n t ↔ x ^ t = 1 ∨ x ^ t = -1 :=
  sorry

/-- Source form of the membership spec: `x ∈ tPowerPreimage n t` iff there is an integer `m` with
`x ^ t = (-1) ^ m`, i.e. `x ^ t ∈ {±1}`. -/
theorem mem_tPowerPreimage_iff_pow_eq_zpow_neg_one (n t : ℕ) (x : (ZMod n)ˣ) :
    x ∈ tPowerPreimage n t ↔ ∃ m : ℤ, x ^ t = (-1 : (ZMod n)ˣ) ^ m :=
  sorry

end Ch10
