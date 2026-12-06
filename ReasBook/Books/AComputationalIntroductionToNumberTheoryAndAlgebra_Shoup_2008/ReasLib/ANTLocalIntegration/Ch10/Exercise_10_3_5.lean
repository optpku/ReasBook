/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_5_RootsCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_5_PolyRough
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_5_PrimeProduct
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Exercise 10.3.5 (Shoup, Exercise 10.9): rough counts of polynomial values

Source (Shoup, Exercise 10.9, labelled `Exercise 10.3.5` in this pipeline): for an integer
polynomial `f`, real `x ≥ 0`, `y ≥ 0`, let `R_f(x, y)` count the positive integers `t ≤ x` with
`f(t)` `y`-rough, and let `ω_f(m)` count the `t ∈ {0, …, m - 1}` with `f(t) ≡ 0 (mod m)`. Then
`|R_f(x, y) - x · ∏_{p ≤ y} (1 - ω_f(p)/p)| ≤ ∏_{p ≤ y} (1 + ω_f(p))`.
-/

@[expose] public section

namespace Ch10

open Polynomial

/-- Exercise 10.3.5 (Shoup, Exercise 10.9): for an integer polynomial `f` and real `x ≥ 0`,
`y ≥ 0`, the rough count `R_f(x, y)` of `Ch10.polyRoughCount` satisfies
`|R_f(x, y) - x · ∏_{p ≤ y} (1 - ω_f(p)/p)| ≤ ∏_{p ≤ y} (1 + ω_f(p))`,
where `ω_f(p) = Ch10.rootsCountMod f p` counts the integers `t ∈ {0, …, p - 1}` with
`f(t) ≡ 0 (mod p)`, and both products are the source prime products
`Ch10.roughCountMinusProduct` and `Ch10.roughCountPlusProduct` over the primes `p ≤ y`; the plus
product is taken in `ℕ` and coerced to `ℝ`, as in the source. The count `R_f` runs over the
`⌊x⌋` positive integers up to `x`, and roughness of a possibly negative value is applied to
`|f(t)|`. Only `x ≥ 0` and `y ≥ 0` are used from the source's real hypotheses. -/
theorem polyRoughCount_abs_sub_mul_rootsProduct_le (f : ℤ[X]) (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |(polyRoughCount f x y : ℝ) -
        x * roughCountMinusProduct f y| ≤
      (roughCountPlusProduct f y : ℝ) :=
  sorry

/-- Real-factor bridge for the error bound: for an integer polynomial `f` and reals `x ≥ 0`,
`y ≥ 0`, the absolute difference of the rough count `R_f(x, y)` and
`x · ∏_{p ≤ y} (1 - ω_f(p)/p)` is at most the product `∏_{p ≤ y} (1 + (ω_f(p) : ℝ))` of the real
factors `1 + ω_f(p)` over the primes `p ≤ y`. This is the coerced plus product of
`Ch10.polyRoughCount_abs_sub_mul_rootsProduct_le`, rewritten through
`Ch10.roughCountPlusProduct_coe`. -/
theorem polyRoughCount_abs_sub_mul_rootsProduct_le_realFactors (f : ℤ[X]) (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    |(polyRoughCount f x y : ℝ) -
        x * roughCountMinusProduct f y| ≤
      ((Nat.primesLE ⌊y⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ y).attach.prod
        (fun p ↦ 1 + (rootsCountMod f p.1 : ℝ)) :=
  sorry

end Ch10
