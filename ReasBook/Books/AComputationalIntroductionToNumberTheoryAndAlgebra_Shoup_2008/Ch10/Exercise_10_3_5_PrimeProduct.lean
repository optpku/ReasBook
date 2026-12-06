/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_5_RootsCount
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The root-count prime products `∏_{p ≤ y} (1 ∓ ω_f(p)/p)`

For an integer polynomial `f` and real cutoff `y`, this module owns the concrete source products
`Ch10.roughCountMinusProduct f y = ∏_{p ≤ y} (1 - ω_f(p)/p)` and
`Ch10.roughCountPlusProduct f y = ∏_{p ≤ y} (1 + ω_f(p))` (an integer product, coerced in
`Ch10.roughCountPlusProduct_coe`), where `ω_f(p) = Ch10.rootsCountMod f p` counts the integers
`t ∈ {0, …, p - 1}` with `p ∣ f(t)`, and the prime set uses the real cutoff `(p : ℝ) ≤ y`
over `Nat.primesLE ⌊y⌋₊`.
-/

@[expose] public section

namespace Ch10

open Polynomial

/-- The source factor `1 - ω_f(p)/p` at a prime `p`, where the root count `ω_f(p)` is passed
explicitly as `ω`. -/
noncomputable def rootsModFactorMinus (_f : ℤ[X]) (p : ℕ) (ω : ℕ) : ℝ :=
  1 - (ω : ℝ) / p

/-- The integer source factor `1 + ω_f(p)` at a prime `p`, where the root count `ω_f(p)` is
passed explicitly as `ω`; the source product `∏_{p ≤ y} (1 + ω_f(p))` is an integer product. -/
def rootsModNatFactorPlus (ω : ℕ) : ℕ :=
  1 + ω

/-- At a prime `p`, the source factor `1 - ω_f(p)/p` with `ω_f(p) = Ch10.rootsCountMod f p`. -/
noncomputable def rootsModPrimeFactorMinus (f : ℤ[X]) (p : ℕ) (_hp : Nat.Prime p) : ℝ :=
  rootsModFactorMinus f p (rootsCountMod f p)

/-- At a prime `p`, the integer source factor `1 + ω_f(p)` with
`ω_f(p) = Ch10.rootsCountMod f p`. -/
noncomputable def rootsModNatPrimeFactorPlus (f : ℤ[X]) (p : ℕ) (_hp : Nat.Prime p) : ℕ :=
  rootsModNatFactorPlus (rootsCountMod f p)

/-- The integer prime factor `1 + ω_f(p)` is the explicit formula `1 + Ch10.rootsCountMod f p`. -/
theorem rootsModNatPrimeFactorPlus_eq (f : ℤ[X]) (p : ℕ) (hp : Nat.Prime p) :
    rootsModNatPrimeFactorPlus f p hp = 1 + rootsCountMod f p :=
  sorry

/-- The product `∏_{p ≤ y} (1 - ω_f(p)/p)` over the primes `p ≤ y`. -/
noncomputable def roughCountMinusProduct (f : ℤ[X]) (y : ℝ) : ℝ :=
  ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod fun p ↦
    rootsModPrimeFactorMinus f p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)

/-- The integer product `∏_{p ≤ y} (1 + ω_f(p))` over the primes `p ≤ y`, multiplied in `ℕ` as
in the source. -/
noncomputable def roughCountPlusProduct (f : ℤ[X]) (y : ℝ) : ℕ :=
  ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod fun p ↦
    rootsModNatPrimeFactorPlus f p.1 (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1)

/-- The minus product unfolds to the explicit filtered finite product of `1 - ω_f(p)/p`, with the
prime root count `ω_f(p) = Ch10.rootsCountMod f p`. -/
theorem roughCountMinusProduct_def (f : ℤ[X]) (y : ℝ) :
    roughCountMinusProduct f y =
      ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod
        (fun p ↦ rootsModFactorMinus f p.1 (rootsCountMod f p.1)) :=
  sorry

/-- The plus product unfolds to the explicit integer filtered product of the factors
`1 + ω_f(p)`. -/
theorem roughCountPlusProduct_def (f : ℤ[X]) (y : ℝ) :
    roughCountPlusProduct f y =
      ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod
        (fun p ↦ rootsModNatFactorPlus (rootsCountMod f p.1)) :=
  sorry

/-- The real view of the plus product: its coercion is the product of the real factors
`1 + (ω_f(p) : ℝ)` over the primes `p ≤ y`. -/
theorem roughCountPlusProduct_coe (f : ℤ[X]) (y : ℝ) :
    (roughCountPlusProduct f y : ℝ) =
      ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod
        (fun p ↦ 1 + (rootsCountMod f p.1 : ℝ)) :=
  sorry

end Ch10
