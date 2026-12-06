/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_3_2_SquareIndex
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Exercise 6.3.2: `[Zₙ^* : (Zₙ^*)²] = 2ʳ` for odd `n`

Shoup, Exercise 6.16 (§6.3 Cosets and quotient groups): let `n` be an odd positive integer with
prime factorization `n = p₁^{e₁}···pᵣ^{eᵣ}` (`p₁, …, pᵣ` distinct primes). Then the index of the
square subgroup `(Zₙ^*)²` in the unit group `Zₙ^*` is `2ʳ`:

`[Zₙ^* : (Zₙ^*)²] = 2ʳ`.

Here `Zₙ^*` is the unit group `(ZMod n)ˣ`, the square subgroup `(Zₙ^*)²` is mathlib's canonical
`Subgroup.square (ZMod n)ˣ = {s | IsSquare s}`, its index in `Zₙ^*` is
`(Subgroup.square (ZMod n)ˣ).index`, and the number `r` of distinct primes is
`n.primeFactors.card`. The prime factorization is packaged
by the Chinese remainder isomorphism `ZMod n ≃+* ∏ᵢ ZMod (pᵢ^{eᵢ})`, which restricts to the unit
group decomposition `(ZMod n)ˣ ≃* ∏ᵢ (ZMod pᵢ^{eᵢ})ˣ` via `MulEquiv.prodUnits`; each factor
`(ZMod pᵢ^{eᵢ})ˣ` is cyclic of even order, so its square subgroup has index two.

The abstract reusable facts underlying the computation — the per-factor index-two result
`index_square_eq_two_of_even_of_isCyclic` and index multiplicativity `index_square_prod` — live in
`Ch6.Exercise_6_3_2_SquareIndex`.
-/

public section

namespace Ch6

/-- If `n` is an odd positive integer, then the index of the square subgroup
`(Zₙ^*)² = Subgroup.square (ZMod n)ˣ` in the unit group `Zₙ^* = (ZMod n)ˣ` is `2ʳ`, where `r` is the
number of distinct primes dividing `n`, encoded as `n.primeFactors.card`. This is the source's
`[Zₙ^* : (Zₙ^*)²] = 2ʳ` with `n = p₁^{e₁}···pᵣ^{eᵣ}`. -/
theorem exercise_6_3_2 (n : ℕ) (hn : Odd n) :
    (Subgroup.square (ZMod n)ˣ).index = 2 ^ n.primeFactors.card :=
  sorry

/-- Exercise 6.3.2 (1): for an odd prime `p` and `e > 0`, the group of units of `ZMod (p ^ e)`
is cyclic of even order `p^(e-1) * (p-1)`, so its square subgroup has index two. -/
theorem exercise_6_3_2_prime_pow
    (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) :
    (Subgroup.square (ZMod (p ^ e))ˣ).index = 2 :=
  sorry

/-- Exercise 6.3.2 (2): membership bridge for the square subgroup. An element
`u` of `Zₙ^* = (ZMod n)ˣ` lies in the square subgroup `(Zₙ^*)² = Subgroup.square (ZMod n)ˣ` exactly
when `u` is a square, `IsSquare u`. This exposes the source's `(Zₙ^*)² = {x² : x ∈ Zₙ^*}` as the
canonical `Subgroup.square` membership. -/
theorem mem_square_units_zmod (n : ℕ) (u : (ZMod n)ˣ) :
    u ∈ Subgroup.square (ZMod n)ˣ ↔ IsSquare u :=
  sorry

end Ch6

end

-- Canonical mathlib owners and item declarations for Exercise 6.3.2: the unit group `Zₙ^*`, its
-- square subgroup, the index, the number of distinct primes, and the Chinese remainder unit
-- decomposition underlying the computation.
#check @Subgroup.square
#check @Subgroup.mem_square
#check @Subgroup.index
#check @Subgroup.index_eq_card
#check @IsSquare
#check @ZMod.chineseRemainder
#check @MulEquiv.prodUnits
#check @ZMod.isCyclic_units_of_prime_pow
#check @Nat.primeFactors
#check @Nat.mem_primeFactors
#check Ch6.exercise_6_3_2
#check Ch6.exercise_6_3_2_prime_pow
#check Ch6.mem_square_units_zmod
