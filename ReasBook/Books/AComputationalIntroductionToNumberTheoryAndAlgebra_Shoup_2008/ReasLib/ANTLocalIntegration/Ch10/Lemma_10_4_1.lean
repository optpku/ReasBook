/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Lemma_10_4_1_PowerRange
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_2_CRT
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Source §10.4, Lemma 10.4.1: the image of the `t`-power map

For `n = p * q` with `p`, `q` distinct primes congruent to `3` mod `4` (`f = t * 2 ^ h` a non-zero
multiple of the exponent of `(ZMod n)ˣ` with `t` odd, encoded here by `(p - 1) / 2 ∣ t` and
`(q - 1) / 2 ∣ t`), the `t`-power map `ρ = powMonoidHom t` has image `Im ρ = tPowerRange n t`, and
the Chinese remainder ring isomorphism `θ : ZMod n → ZMod p × ZMod q` satisfies
`θ(Im ρ) = (Z*_p)^t × (Z*_q)^t = {±1} × {±1}`.

Since `(p - 1) / 2` is odd and `(p - 1) / 2 ∣ t`, one has `gcd(t, p - 1) = (p - 1) / 2`, so the
`t`-power image on `(ZMod p)ˣ` is the two-element subgroup `{±1}`, expressed below as the canonical
`Subgroup.zpowers (-1)`; the assertion for `q` is the `p := q` specialization, matching the
source's "likewise for `q`".

The reusable range owner `Ch10.tPowerRange` and its `mem_iff`/cardinality companions live in
`Ch10/Lemma_10_4_1_PowerRange.lean`. Both assertions use the power-map range directly.
-/

@[expose] public section

namespace Ch10

open ZMod

/-- The local power image is contained in the two signs. -/
theorem tPower_eq_one_or_neg_one {p t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdiv : (p - 1) / 2 ∣ t) (v : (ZMod p)ˣ) :
    v ^ t = 1 ∨ v ^ t = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨a, ha⟩ := hdiv
  have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hv : v ^ (p - 1) = 1 := by rw [← hcard]; exact pow_card_eq_one
  have he : t * 2 = (p - 1) * a := calc
    t * 2 = (2 * ((p - 1) / 2)) * a := by rw [ha]; ac_rfl
    _ = (p - 1) * a := by rw [heven]
  have hs : (v ^ t) ^ 2 = 1 := by rw [← pow_mul, he, pow_mul, hv, one_pow]
  have hs' : ((↑(v ^ t) : ZMod p)) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hs
  rcases sq_eq_one_iff.mp hs' with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-- Lemma 10.4.1: for a prime `p ≡ 3 (mod 4)` and odd `t` with `(p - 1) / 2 ∣ t` (the
`f = t * 2 ^ h` setting), the image of `(ZMod p)ˣ` under the `t`-power map is the order-`2`
subgroup `{±1}`, i.e. `(Z*_p)^t = Subgroup.zpowers (-1)`. The source's "likewise for `q`" is the
`p := q` specialization. -/
theorem tPowerRange_eq_zpowers_neg_one {p t : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ht : Odd t) (hdiv : (p - 1) / 2 ∣ t) :
    tPowerRange p t = Subgroup.zpowers (-1 : (ZMod p)ˣ) := by
  change (powMonoidHom t : (ZMod p)ˣ →* (ZMod p)ˣ).range = _
  apply le_antisymm
  · intro u hu
    obtain ⟨v, rfl⟩ := hu
    change v ^ t ∈ _
    rcases tPower_eq_one_or_neg_one hp hp4 hdiv v with h | h
    · rw [h]
      exact Subgroup.one_mem _
    · rw [h]
      exact Subgroup.mem_zpowers _
  · refine Subgroup.zpowers_le.mpr ?_
    exact ⟨-1, ht.neg_one_pow⟩

/-- Lemma 10.4.1 (CRT clause): for `n = p * q` with `p`, `q` distinct primes, transporting the
`t`-power image `Im ρ = tPowerRange n t` along the CRT unit-group isomorphism
`ZMod.unitsEquivPi hn` gives the corresponding `t`-power image on the product of the local unit
groups, `θ(Im ρ) = (Z*_p)^t × (Z*_q)^t`. -/
theorem map_unitsEquivPi_tPowerRange {p q n t : ℕ} (hn : n ≠ 0) (hpq : n = p * q)
    (hp : p.Prime) (hq : q.Prime) (hpq_ne : p ≠ q) :
    (tPowerRange n t).map (ZMod.unitsEquivPi hn).toMonoidHom =
      (powMonoidHom t : (Π r : n.primeFactors, (ZMod (r ^ n.factorization r))ˣ) →*
        Π r : n.primeFactors, (ZMod (r ^ n.factorization r))ˣ).range := by
  exact (ZMod.unitsEquivPi hn).map_range_powMonoidHom t

end Ch10

-- Canonical owners reused above (verification block, not new declarations).
#check @powMonoidHom
#check @IsCyclic.card_powMonoidHom_range
#check @MulEquiv.map_range_powMonoidHom
#check @ZMod.isCyclic_units_prime
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers_iff
#check @ZMod.unitsEquivPi
