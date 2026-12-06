/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_1_2_Divisors

open Polynomial Finset

/-!
# Operation counts for the polynomial analog of Shoup's Exercises 3.26–3.28

Source `Exercise 17.1.2` asks for `O(len(n)²)` algorithms for the product `n = ∏ᵢ f i`, the
remainder tuple `(p mod fᵢ)ᵢ`, and the cofactor tuple `(n / fᵢ)ᵢ`. This module owns the concrete
deterministic step counts: the §17.1 schoolbook multiplication count and the Algorithm 17.1.2
division count, together with the family-level schedules actually executed: the running-product fold
of the multiplication algorithm (each step charges the current partial product against the next
factor) and the sums charging one division per listed divisor. `len` is `PolyQuotient.polyLen`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]
variable {ι : Type*} [LinearOrder ι]

/-- The deterministic unit-cost operation count of Algorithm 17.1.1 on factors of lengths `k` and
`ℓ`: the `k + ℓ - 1` clearing steps of `for i ← 0 to k + ℓ - 2 do cᵢ ← 0` plus the `k · ℓ`
accumulate steps of `for i ← 0 to k - 1 do for j ← 0 to ℓ - 1 do c_{i+j} ← c_{i+j} + aᵢ · bⱼ`,
the source's `O(kℓ)`. -/
def polyMulOpCount (k ℓ : ℕ) : ℕ :=
  (k + ℓ - 1) + k * ℓ

/-- The deterministic unit-cost operation count of Algorithm 17.1.2 on a dividend of length `k` and
a divisor of length `ℓ`: `k - ℓ + 1` outer steps, each with an inner loop over `ℓ` indices, the
source's `O(ℓ · (k - ℓ + 1))`. -/
def polyDivOpCount (ℓ k : ℕ) : ℕ :=
  if k < ℓ then 0 else ℓ * (k - ℓ + 1)

/-- The per-step operation count for the running-product schedule `o` with partial-product list
`p` and factor list `l`: each step multiplies the current partial product (`p.headD 0`, the
accumulator) by the next factor (`l.headD 0`) with the §17.1 schoolbook multiplication of
Algorithm 17.1.1, and the recursion over the pair `(p, l)` charges exactly that. -/
noncomputable def productStepCount (p : R[X]) (g : R[X]) : ℕ :=
  PolyQuotient.polyMulOpCount (polyLen p) (polyLen g)

/-- The operation count of multiplying the family out: the schedule combining the running partial
products `runningProduct` and the factor list `s.sort`, each step charged its §17.1 schoolbook
multiplication count by `productStepCount`. This is the actual execution of the multiplication
algorithm, so every charge uses the current partial-product length, never the final product's. -/
noncomputable def productStepCost (f : ι → R[X]) (s : Finset ι) : ℕ :=
  1 + ∑ i ∈ s, productStepCount (∏ j ∈ s.filter (fun j ↦ j < i), f j) (f i)

/-- Defining equation of the product step count. -/
theorem productStepCost_def (f : ι → R[X]) (s : Finset ι) :
    productStepCost f s = 1 + ∑ i ∈ s, productStepCount (∏ j ∈ s.filter (fun j ↦ j < i), f j) (f i) :=
  sorry

/-- Defining equation of the running-product step count. -/
theorem productStepCount_def (p g : R[X]) :
    productStepCount p g = PolyQuotient.polyMulOpCount (polyLen p) (polyLen g) :=
  sorry

/-- The operation count of forming the residue tuple: reducing the dividend `p` by each divisor
`f i` costs the Algorithm 17.1.2 division count `polyDivOpCount`. -/
noncomputable def residueStepCost (p : R[X]) (f : ι → R[X]) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, polyDivOpCount (polyLen (f i)) (polyLen p)

/-- Defining equation of the residue step count. -/
theorem residueStepCost_def (p : R[X]) (f : ι → R[X]) (s : Finset ι) :
    residueStepCost p f s =
      ∑ i ∈ s, polyDivOpCount (polyLen (f i)) (polyLen p) :=
  sorry

/-- The operation count of forming the cofactor tuple: dividing the common product `n` by each
`f i` costs the Algorithm 17.1.2 division count `polyDivOpCount`. -/
noncomputable def cofactorStepCost (f : ι → R[X]) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, polyDivOpCount (polyLen (f i)) (polyLen (totalDivisor f s))

/-- Defining equation of the cofactor step count. -/
theorem cofactorStepCost_def (f : ι → R[X]) (s : Finset ι) :
    cofactorStepCost f s =
      ∑ i ∈ s, polyDivOpCount (polyLen (f i)) (polyLen (totalDivisor f s)) :=
  sorry

/-- The input range implies `len(p) ≤ len(n)` for a nonzero common divisor `n`. -/
theorem InRange_polyLen_le (p : R[X]) (f : ι → R[X]) (s : Finset ι)
    (hn : totalDivisor f s ≠ 0) (hrange : InRange p f s) :
    polyLen p ≤ polyLen (totalDivisor f s) :=
  sorry

/-- A single §17.1 schoolbook multiplication of polynomials of lengths at most `len(n)` costs at
most `len(n)^2` operations. -/
theorem productStepCost_le (k ℓ n : ℕ) (hk : k ≤ n) (hℓ : ℓ ≤ n) :
    polyMulOpCount k ℓ ≤ (n+1) ^ 2 :=
  sorry

/-- A single Algorithm 17.1.2 division of a polynomial of length `k` by a polynomial of length
`ℓ ≤ k ≤ len(n)` costs at most `len(n)^2` operations. -/
theorem divisionStepCost_le (ℓ k n : ℕ) (hℓ : ℓ ≤ k) (hk : k ≤ n) :
    polyDivOpCount ℓ k ≤ n ^ 2 :=
  sorry

end PolyQuotient

end
