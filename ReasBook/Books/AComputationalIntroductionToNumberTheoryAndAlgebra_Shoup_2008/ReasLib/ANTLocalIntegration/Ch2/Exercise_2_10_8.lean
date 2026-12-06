/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.Group.Even
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.SumTwoSquares
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Exercise 2.10.8 (Shoup, Exercise 2.40): `(Z_n^*)^4 = (Z_n^*)^2` for prime divisors `≡ 3 (mod 4)`

Source: show that if `p` is an odd prime with `p ≡ 3 (mod 4)`, then `(Z_p^*)^4 = (Z_p^*)^2`.
More generally, show that if `n` is an odd positive integer with `p ≡ 3 (mod 4)` for each prime
`p ∣ n`, then `(Z_n^*)^4 = (Z_n^*)^2`.

Translation dictionary used below: the residue ring `Z_n` is `ZMod n` and its unit group `Z_n^*`
is `(ZMod n)ˣ`; the source's set of `m`th powers `(Z_n^*)^m := { β^m : β ∈ Z_n^* }` is the
§2.8.1 project owner `ZMod.Units.mthPowers n m`, the range of the `m`th-power endomorphism
`β ↦ β^m` of `(ZMod n)ˣ`. The assertions are therefore equalities of the `Submonoid (ZMod n)ˣ`
owners `ZMod.Units.mthPowers n 4` and `ZMod.Units.mthPowers n 2`; the source's `≡ 3 (mod 4)` is
`Nat.ModEq 4 p 3`, and the oddness of `p` is a consequence of that congruence (a prime with
`p ≡ 3 (mod 4)` is odd) rather than a separate hypothesis, while for the general clause the
source's oddness of `n` is the explicit hypothesis `Odd n`.

The mathematical engine is that `Z_n^*` is a finite abelian group whose `m`th-power sets are the
ranges of the power endomorphisms `zpowGroupHom m`. For an odd prime `p ≡ 3 (mod 4)` the unit
group `Z_p^*` — and more generally `Z_{p^e}^* = (ZMod (p ^ e))ˣ` — is cyclic of order `(p - 1)`,
whose square subgroup `(Z_{p^e}^*)^2` has odd order `(p - 1) / 2`; on a finite group of odd order
the squaring endomorphism is bijective, so `(Z_{p^e}^*)^4 = (Z_{p^e}^*)^2`. The general modulus
reduces to this prime-power case through the Chinese remainder decomposition of `ZMod n` over the
prime-power factors of `n`. The reusable mathlib anchor for the underlying group-theoretic step is
`pow_mem_range_pow_of_coprime`, and the cyclicity and order of the prime-power unit group are
`ZMod.isCyclic_units_of_prime_pow` and `ZMod.card_units_eq_totient`.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod.Units

/-- Helper engine for Exercise 2.10.8: for an odd prime `p` with `p ≡ 3 (mod 4)` and a positive
integer `e`, the set of fourth powers in the unit group `Z_{p^e}^* = (ZMod (p ^ e))ˣ` coincides
with the set of squares, `(Z_{p^e}^*)^4 = (Z_{p^e}^*)^2`. This is the prime-power case underlying
the general clause; `Z_{p^e}^*` is cyclic of order `(p - 1) p ^ (e - 1)`, whose `2`-part is exactly
`2`, so `(Z_{p^e}^*)^2` has odd order and squaring is bijective on it. -/
theorem mthPowers_four_eq_two_of_prime_pow (p e : ℕ) [Fact p.Prime] (hp : p ≡ 3 [MOD 4])
    (he : 0 < e) :
    mthPowers (p ^ e) 4 = mthPowers (p ^ e) 2 :=
  sorry

/-- Exercise 2.10.8 (1) (Shoup, Exercise 2.40, prime clause): if `p` is an odd prime with
`p ≡ 3 (mod 4)`, then the fourth powers and the squares in `Z_p^*` coincide,
`(Z_p^*)^4 = (Z_p^*)^2`. Oddness is implied by the congruence `p ≡ 3 (mod 4)`. -/
theorem mthPowers_four_eq_two_of_prime (p : ℕ) [Fact p.Prime] (hp : p ≡ 3 [MOD 4]) :
    mthPowers p 4 = mthPowers p 2 :=
  sorry

/-- Exercise 2.10.8 (2) (Shoup, Exercise 2.40, general clause): if `n` is an odd positive integer
with `p ≡ 3 (mod 4)` for each prime `p ∣ n`, then the fourth powers and the squares in `Z_n^*`
coincide, `(Z_n^*)^4 = (Z_n^*)^2`. The hypothesis on the prime divisors is the source's
`∀ p ∈ n.primeFactors, p ≡ 3 (mod 4)`. -/
theorem mthPowers_four_eq_two_of_primeFactors (n : ℕ) (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p ≡ 3 [MOD 4]) :
    mthPowers n 4 = mthPowers n 2 :=
  sorry

/-- Membership companion for Exercise 2.10.8 (1): for an odd prime `p ≡ 3 (mod 4)`, a unit
`α ∈ Z_p^*` is a fourth power if and only if it is a square. This is the element-level reading of
the source equality `(Z_p^*)^4 = (Z_p^*)^2`, exposed for theorem-hypothesis use. -/
theorem mem_mthPowers_four_iff_mem_mthPowers_two_of_prime (p : ℕ) [Fact p.Prime]
    (hp : p ≡ 3 [MOD 4]) (α : (ZMod p)ˣ) :
    α ∈ mthPowers p 4 ↔ α ∈ mthPowers p 2 :=
  sorry

/-- Membership companion for Exercise 2.10.8 (2): for an odd positive integer `n` whose prime
divisors are all `≡ 3 (mod 4)`, a unit `α ∈ Z_n^*` is a fourth power if and only if it is a
square. This is the element-level reading of the source equality `(Z_n^*)^4 = (Z_n^*)^2`. -/
theorem mem_mthPowers_four_iff_mem_mthPowers_two_of_primeFactors (n : ℕ) (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p ≡ 3 [MOD 4]) (α : (ZMod n)ˣ) :
    α ∈ mthPowers n 4 ↔ α ∈ mthPowers n 2 :=
  sorry

end ZMod.Units

end

-- Canonical anchors for this item: the `m`th-power set owner and its membership API, the
-- group-theoretic engine relating power ranges under a coprime exponent, and the cyclicity, order,
-- and `p ≡ 3 (mod 4)` vocabulary of the residue-ring unit groups. Pure reuse, not new declarations.
#check @ZMod.Units.mthPowers
#check @ZMod.Units.mem_mthPowers
#check @pow_mem_range_pow_of_coprime
#check @ZMod.isCyclic_units_of_prime_pow
#check @ZMod.card_units_eq_totient
#check @ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three
