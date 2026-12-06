/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The prime product `∏_{p ≤ y} (1 - 1/p)`

Source (Shoup, Theorem 10.5): the rough count `R(x, y)` is approximated by
`x · ∏_{p ≤ y} (1 - 1/p)`. This module owns the concrete real product over the primes
`p ≤ y`, cut off by `⌊y⌋₊` and using the real comparison `(p : ℝ) ≤ y`, together with its
unfolding, sign, and primorial-bridge companions.
-/

@[expose] public section

namespace Ch10

/-- The source product `∏_{p ≤ y} (1 - 1/p)`, as a concrete finite product over the primes
`p ≤ ⌊y⌋₊` that satisfy the real comparison `(p : ℝ) ≤ y`. -/
noncomputable def primeProduct (y : ℝ) : ℝ :=
  ((Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).prod (fun p ↦ 1 - (p : ℝ)⁻¹)

/-- The prime product is the explicit filtered finite product of the factors `1 - 1/p`. -/
theorem primeProduct_def (y : ℝ) :
    primeProduct y =
      ((Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).prod (fun p ↦ 1 - (p : ℝ)⁻¹) :=
  sorry

/-- The prime product is nonnegative: every factor `1 - 1/p` with `p` prime is nonnegative. -/
theorem primeProduct_nonneg (y : ℝ) : 0 ≤ primeProduct y :=
  sorry

/-- The prime product vanishes for `y < 1` and is at most `1` for `y ≥ 0`. -/
theorem primeProduct_le_one (y : ℝ) (hy : 0 ≤ y) : primeProduct y ≤ 1 :=
  sorry

/-- Bridge to the primorial: the prime product equals the quotient `y# / ∏_{p ≤ y} p` of the
integer primorial `primorial ⌊y⌋₊` by the real product of the same primes. -/
theorem primeProduct_eq_primorial (y : ℝ) :
    primeProduct y =
      (primorial ⌊y⌋₊ : ℝ) /
        ((Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).prod (fun p ↦ (p : ℝ)) :=
  sorry

end Ch10
