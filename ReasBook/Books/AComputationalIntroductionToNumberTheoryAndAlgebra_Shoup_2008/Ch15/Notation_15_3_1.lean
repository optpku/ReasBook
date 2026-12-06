/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Notation_15_3_1_PrimeUnits

/-!
# Notation 15.3.1: the primes `p₁, …, p_k` up to `y` and the units `πᵢ = [pᵢ]ₙ ∈ Zₙ^*`

Shoup, §15.3 *An algorithm for factoring integers*. Let `p₁, …, p_k` be the primes up to the
smoothness parameter `y`, and let

> `πᵢ := [pᵢ]ₙ ∈ Zₙ^*`   for `i = 1, …, k`.

The reusable owners live in `Ch15.Notation_15_3_1_PrimeUnits`: the finite set `Nat.primesLE y` of
primes up to `y`, its canonical increasing enumeration `Ch15.selectionPrime y i` indexed by
`i : Fin (Nat.primesLE y).card`, and the family `Ch15.primeUnits n y i h` of units in `(ZMod n)ˣ`
under the §15.3 standing assumptions `h : Ch15.IsFactorInput n y`, together with the membership,
primality and bound companions of `selectionPrime`, the defining equation `primeUnits_def`, the
display bridge `primeUnits_coe`, and the coprimality `primeUnits_coprime`. The general
coprime-input constructor is `Ch15.primeUnitsOfCoprime`.
-/

public section

namespace Ch15

-- Notation 15.3.1: the primes `p₁, …, p_k` up to `y`, the family `πᵢ := [pᵢ]ₙ ∈ Zₙ^*`, and its
-- principal companion API.
#check @Nat.primesLE
#check @Nat.mem_primesLE
#check @Ch15.selectionPrime
#check @Ch15.selectionPrime_mem
#check @Ch15.selectionPrime_prime
#check @Ch15.selectionPrime_le
#check @Ch15.primeUnit
#check @Ch15.primeUnit_coe
#check @Ch15.IsFactorInput
#check @Ch15.primeUnits
#check @Ch15.primeUnits_coprime
#check @Ch15.primeUnits_def
#check @Ch15.primeUnits_coe
#check @Ch15.primeUnits_coprime_of_isFactorInput
#check @Ch15.primeUnitsOfCoprime
#check @Ch15.primeUnitsOfCoprime_coe

end Ch15

end
