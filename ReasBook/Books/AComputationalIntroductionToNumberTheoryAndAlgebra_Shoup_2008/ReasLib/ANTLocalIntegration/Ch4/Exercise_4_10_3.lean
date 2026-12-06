/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Exercise 4.10.3 (source Exercise 4.26, §4.7): the small encryption exponent attack

Source (Shoup, §4.7, Exercise 4.26). To speed up RSA encryption one may choose a very small
encryption exponent; this exercise develops the "small encryption exponent attack". Bob, Bill, and
Betty have RSA public keys with moduli `n1`, `n2`, `n3` and all three use encryption exponent `3`.
Assume `{n1, n2, n3}` is pairwise relatively prime. Alice sends an encryption of the same message to
all three — she encodes her message as an integer `a` with `0 ≤ a < min {n1, n2, n3}` and computes
the three encrypted messages `βi := [a ^ 3]_{ni}` for `i = 1, …, 3`. The exercise asks to show how
to recover Alice's message from these three encrypted messages.

Formalization map. The three keys (and received encryptions) are indexed by `Fin 3`, matching the
source's `i = 1, …, 3` rather than a hardcoded triple. The recovery procedure is the Chinese
remainder step: `RSA.crtCombination` combines the received residues into the unique integer in
`[0, n1 * n2 * n3)` congruent to each `βi` modulo `ni`; `RSA.crtCombination_spec` records the
CRT owner's output (the three congruences together with the product bound). Because the message
bound forces `a ^ 3 < n1 * n2 * n3`, the CRT-combined value is exactly `a ^ 3`, so `a` is recovered
as its integer cube root. This is the content of `RSA.smallExponentRecovery`: given that each
received `βi` is the reduced third power `[a ^ 3]_{ni}` of a message `a` with
`0 ≤ a < min {n1, n2, n3}`, the CRT-combined value equals `a ^ 3`, so `a = Nat.nthRoot 3
(RSA.crtCombination β n …)`. The source's `[a ^ 3]_{ni}` is expressed through the reduced-residue
equalities `βi = a ^ 3 % ni` and, equivalently, the congruences `a ^ 3 ≡ βi [MOD ni]`. The
companions `RSA.threeModuliCube_lt_product` (the product bound) and `RSA.crtEncryption_iff` (the
`ZMod.prodEquivPi` reading of the CRT residue) support the recovery.
-/

public section

namespace RSA

/-- The Chinese remainder combination of the received encryptions `β` under the moduli `n` over the
three keys `Fin 3`: the unique integer in `[0, ∏ i, n i)` congruent to `β i` modulo `n i`. This is the
explicit procedure datum behind the source's "recover Alice's message from these three encrypted
messages"; it reuses the canonical mathlib owner `Nat.chineseRemainderOfFinset` while keeping the
subtype witness out of the public surface. -/
def crtCombination (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n)) : ℕ :=
  (Nat.chineseRemainderOfFinset β n Finset.univ hn hc).val

/-- Specification of `RSA.crtCombination`: the combined integer is congruent to each received
encryption `β i` modulo `n i` and lies below the product `n 1 * n 2 * n 3`. This exposes the
properties of the CRT datum through named API rather than unfolding the subtype witness. -/
theorem crtCombination_spec (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n)) :
    (∀ i, crtCombination β n hn hc ≡ β i [MOD n i])
      ∧ crtCombination β n hn hc < n 0 * n 1 * n 2 :=
  sorry

/-- Definitional companion for `RSA.crtCombination`: the combined value is the underlying integer of
the CRT subtype produced by `Nat.chineseRemainderOfFinset`, so downstream users can unfold it
through this named lemma instead of reasoning about the subtype projection. -/
theorem crtCombination_def (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n)) :
    crtCombination β n hn hc
      = (Nat.chineseRemainderOfFinset β n Finset.univ hn hc).val :=
  sorry

/-- The cube of the message stays below the product of the three moduli: since
`a < min {n 0, n 1, n 2}`, each factor satisfies `a < n i`, so `a ^ 3 < n 0 * n 1 * n 2`. This is
the arithmetic side condition that makes the CRT combination of the three third-power residues the
unreduced power `a ^ 3`. -/
theorem threeModuliCube_lt_product (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) (a : ℕ)
    (ha : a < min (min (n 0) (n 1)) (n 2)) :
    a ^ 3 < n 0 * n 1 * n 2 :=
  sorry

/-- Exercise 4.10.3: the small encryption exponent attack. Bob, Bill, and Betty use pairwise-coprime
RSA moduli `n 0, n 1, n 2` with the common encryption exponent `3`. Alice encodes one message as an
integer `a` with `0 ≤ a < min {n 0, n 1, n 2}` and sends the three encrypted messages
`β i = [a ^ 3]_{n i}`. Then the CRT combination of the received residues is the unreduced third
power: `RSA.crtCombination β n … = a ^ 3`. Consequently Alice's message is recovered as
`Nat.nthRoot 3 (RSA.crtCombination β n …)`, since `a ^ 3 < n 0 * n 1 * n 2` cannot wrap around the
product modulus. -/
theorem smallExponentRecovery (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n))
    (a : ℕ) (ha0 : 0 ≤ a) (ha : a < min (min (n 0) (n 1)) (n 2))
    (enc : ∀ i, β i = a ^ 3 % n i) :
    crtCombination β n hn hc = a ^ 3 :=
  sorry

/-- Cube-root form of `RSA.smallExponentRecovery`: under the same hypotheses, the integer cube root
of the CRT-combined value returns Alice's message, `Nat.nthRoot 3 (RSA.crtCombination β n …) = a`.
This is the explicit recovery procedure: combine the received encryptions, then take the integer
cube root. -/
theorem crtCombination_nthRoot (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n))
    (a : ℕ) (ha0 : 0 ≤ a) (ha : a < min (min (n 0) (n 1)) (n 2))
    (enc : ∀ i, β i = a ^ 3 % n i) :
    Nat.nthRoot 3 (crtCombination β n hn hc) = a :=
  sorry

/-- The CRT-combined residue carries the same third power as the received encryptions: modulo each
modulus `n i`, the combined value `RSA.crtCombination β n …` agrees with `β i` and hence with the raw
cube. Equivalently, this is the source's identity that `[a ^ 3]_{n i}` is simultaneously the residue
of `a ^ 3` and of the CRT combination, read through the canonical ring isomorphism
`ZMod.prodEquivPi` on `ZMod (∏ i, n i)`. -/
theorem crtEncryption_iff (β n : Fin 3 → ℕ) (hn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), n i ≠ 0)
    (hc : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise (Function.onFun Nat.Coprime n)) :
    ∀ i, (crtCombination β n hn hc : ZMod (n i)) = β i :=
  sorry

end RSA

public section

/-! Canonical owners and tools cited by this exercise, recorded for reuse:

* `Nat.chineseRemainderOfFinset` — the Chinese remainder combination of a residue family over a
  finite index set into an integer in `[0, ∏ i, s i)`, the tool behind `RSA.crtCombination`.
* `Nat.chineseRemainderOfFinset_lt_prod` — the bound `k < ∏ i ∈ t, s i` on that combination, the
  product bound of `RSA.crtCombination_spec`.
* `ZMod.prodEquivPi` — the ring isomorphism `ZMod (∏ i, a i) ≃+* ∀ i, ZMod (a i)` for pairwise
  coprime `a`, the `ZMod`-level form of the CRT step.
* `ZMod.chineseRemainder` — the two-modulus case `ZMod (m * n) ≃+* ZMod m × ZMod n`.
* `Nat.ModEq.pow` — lifting a congruence `a ≡ b [MOD n]` to `a ^ m ≡ b ^ m [MOD n]`, the tool
  relating the message `a` to its third power `a ^ 3`. -/

#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check ZMod.prodEquivPi
#check ZMod.chineseRemainder
#check Nat.ModEq.pow
