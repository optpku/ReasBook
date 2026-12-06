/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.FieldTheory.Finite.Basic

open Subgroup

public section

namespace Ch15

/-- The unit group `(ZMod p)ˣ` has `m * q` elements when `p` is prime and
`m * q = p - 1`; this is a cardinality restatement of Mathlib's
`ZMod.card_units` together with the hypothesis on `m` and `q`. -/
theorem natCard_units_zmod_eq_mul (p m q : ℕ) (hp : p.Prime) (hm : m * q = p - 1) :
    Nat.card (ZMod p)ˣ = m * q := sorry

/-- Coprimality of the two subgroup orders: if `q` is prime and `q ∤ m`, then
`m` and `q` are coprime; consequently orders `q` and `m` of the subgroups `G`
and `H` are coprime. -/
theorem natCard_coprime_of_prime_not_dvd (q m : ℕ) (hq : q.Prime) (hqm : ¬ q ∣ m) :
    Nat.Coprime m q := sorry

/-- Proposition 15.2.1: let `p` and `q` be primes with `m * q = p - 1` and
`q ∤ m`, let `H` be the subgroup of `(ZMod p)ˣ` of order `m`, and let `G` be a
subgroup of `(ZMod p)ˣ` of order `q`. Since every element of `G ∩ H` has
multiplicative order dividing both `q` and `m` (coprime orders), `G ∩ H = {1}`,
so by Theorem 6.25 the map `ρ : G × H ⟶ (ZMod p)ˣ`, `(β, δ) ↦ β * δ`, is
injective; since `|(ZMod p)ˣ| = m * q = |G × H|`, it is surjective as well.
Equivalently, `G` and `H` are complementary subgroups of `(ZMod p)ˣ`. -/
theorem subgroupProd_isComplement_15_2_1 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hm : m * q = p - 1) (hqm : ¬ q ∣ m) (G H : Subgroup (ZMod p)ˣ)
    (hG : Nat.card G = q) (hH : Nat.card H = m) : H.IsComplement' G := sorry

/-- Bijective-product-map form of the source statement: the map
`ρ : G × H ⟶ (ZMod p)ˣ`, `(β, δ) ↦ β * δ`, is injective and surjective. -/
theorem subgroupProd_bijective_15_2_1 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hm : m * q = p - 1) (hqm : ¬ q ∣ m) (G H : Subgroup (ZMod p)ˣ)
    (hG : Nat.card G = q) (hH : Nat.card H = m) :
    Function.Bijective fun x : G × H ↦ (x.1 : (ZMod p)ˣ) * x.2 := sorry

/-- Trivial-intersection form of the source statement: `G ∩ H = {1}`, read as
`G ⊓ H = ⊥` in `(ZMod p)ˣ`. -/
theorem subgroupProd_inf_eq_bot_15_2_1 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hm : m * q = p - 1) (hqm : ¬ q ∣ m) (G H : Subgroup (ZMod p)ˣ)
    (hG : Nat.card G = q) (hH : Nat.card H = m) : G ⊓ H = ⊥ := sorry

/-- Order-counting form of the source statement: `|G| * |H| = qm = |(ZMod p)ˣ|`,
the cardinality input to surjectivity of `ρ`. -/
theorem subgroupProd_card_mul_15_2_1 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hm : m * q = p - 1) (hqm : ¬ q ∣ m) (G H : Subgroup (ZMod p)ˣ)
    (hG : Nat.card G = q) (hH : Nat.card H = m) :
    Nat.card G * Nat.card H = Nat.card (ZMod p)ˣ := sorry

end Ch15
