/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Group.Even
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_10

/-!
# Theorem 2.9.9: the number of squares in the unit group `Z*_{p^e}`

Source (Shoup, printed as Theorem 2.26, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an
odd prime and `e` a positive integer. Then the set of squares in the unit group `Z*_{p^e}` of the
residue ring `Z_{p^e}` has cardinality `φ (p^e) / 2`:

```text
|(Z*_{p^e})²| = φ (p^e) / 2
```

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; `φ (p^e)` is `(p ^ e).totient`; and the source's set of squares
`(Z*_{p^e})²` is the project owner `ZMod.Units.mthPowers (p ^ e) 2`, the second-power set in the
unit group. Primality is carried as the canonical instance `[Fact p.Prime]`; the source's oddness
`Odd p` and positivity `0 < e` are explicit hypotheses rather than typeclass data. Both side
conditions are mathematically necessary: `p = 2` makes the unit group trivial, and `e = 0` gives
`ZMod (p ^ 0) = ZMod 1` with a trivial unit group, so the count fails.

The general mathematical owner of this identity already exists in mathlib as
`IsCyclic.card_powMonoidHom_range`: for a finite cyclic group `G` the range of the `d`-th power map
has `Nat.card G / (Nat.card G).gcd d` elements. The prime-power unit group
`(ZMod (p ^ e))ˣ` is cyclic by `ZMod.isCyclic_units_of_prime_pow`, its cardinality is `φ (p ^ e)`
by `ZMod.card_units_eq_totient`, and `Nat.totient_prime_pow` gives `φ (p^e) = p^(e - 1) * (p - 1)`,
which is even for odd prime `p`. The labeled declaration below is the source-facing specialization
of that owner to `G = (ZMod (p ^ e))ˣ` and `d = 2`; the canonical owners are recorded as `#check`
anchors rather than restated.
-/

public section

namespace ZMod.Units

/-- Theorem 2.9.9: let `p` be an odd prime and `e` a positive integer. Then the set of squares
`(Z*_{p^e})²` in the unit group `Z*_{p^e} = (ZMod (p^e))ˣ`, owned by the project Submonoid
`ZMod.Units.mthPowers (p^e) 2`, has cardinality `φ (p^e) / 2`, i.e.
`|(ZMod (p^e))ˣ²| = (p^e).totient / 2`. -/
theorem card_mthPowers_prime_pow (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e) :
    Nat.card (mthPowers (p^e) 2) = (p^e).totient / 2 :=
  sorry

/-- Half-cardinality normalization for the square-count theorem: for an odd prime `p` and
positive `e`, the number of squares in `Z*_{p^e} = (ZMod (p ^ e))ˣ` is half the cardinality of
that unit group, `|(Z*_{p^e})²| = |Z*_{p^e}| / 2`. This is the direct normalization in which the
cyclic-group count `IsCyclic.card_powMonoidHom_range` is stated. -/
theorem card_mthPowers_prime_pow_eq_half_card (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) :
    Nat.card (mthPowers (p^e) 2) = Nat.card (ZMod (p^e))ˣ / 2 :=
  sorry

end ZMod.Units

end

-- Canonical anchors for this item: pure reuse, not new declarations. The labeled statement above
-- is an exact specialization of `IsCyclic.card_powMonoidHom_range` to the cyclic prime-power unit
-- group, whose cyclicity, order, and totient value are supplied by the other owners below.
#check @IsCyclic.card_powMonoidHom_range
#check @ZMod.isCyclic_units_of_prime_pow
#check @ZMod.card_units_eq_totient
#check @Nat.totient_prime_pow
#check @ZMod.Units.mem_mthPowers
#check @ZMod.mem_mthPowers_two_iff_isSquare
