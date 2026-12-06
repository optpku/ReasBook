/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_1_2_Divisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_1_2_Costs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

open Polynomial Finset

/-!
# Exercise 17.1 (source Exercise 17.1.2): polynomial analogs of Exercises 3.26–3.28

Shoup §17.1, Exercise 17.1 (locator `Exercise 17.1.2`) reads:

> "State and re-work the polynomial analogs of Exercises 3.26–3.28."

For a finite family of monic divisors `f i ∈ R[X]` (the specialization of the §17.1 side
condition `lc(fᵢ) ∈ Rˣ`) with common product `n = ∏ᵢ f i`:

* (3.26 analog) multiply the family out, in `O(len(n)²)` operations in `R`;
* (3.27 analog) for a dividend `p` of degree below `deg(n)`, form the remainder tuple
  `(p mod fᵢ)ᵢ`, in `O(len(n)²)` operations in `R`;
* (3.28 analog) form the cofactor tuple `(n / fᵢ)ᵢ` of exact quotients, in `O(len(n)²)`
  operations in `R`.

The concrete data (`totalDivisor`, `residueFamily`, `cofactorFamily`, the step counts) and the
§17.1 step models `polyMulOpCount`/`polyDivOpCount` live in the sibling modules
`Ch17.Exercise_17_1_2_Divisors` and `Ch17.Exercise_17_1_2_Costs`. `len` is Shoup's coefficient
length `polyLen`; since Shoup's `k ≤ len(n)`, the assertions are recorded as the concrete
pointwise bounds `cost ≤ len(n)^2 · |s|`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R] [Nontrivial R] [DecidableEq R]
variable {ι : Type*} [LinearOrder ι]

/-- Exercise 17.1.2 (1) (polynomial analog of Exercise 3.26): multiplying out the family
`n = ∏_{i ∈ s} f i` of divisors with unit leading coefficients costs at most `len(n)^2 · |s|`
operations in `R`. -/
theorem exercise_17_1_2_product (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    (hn : totalDivisor f s ≠ 0) :
    productStepCost f s ≤ (polyLen (totalDivisor f s)+1) ^ 2 * (s.card+1) :=
  sorry

/-- Exercise 17.1.2 (2) (polynomial analog of Exercise 3.27): for a dividend `p` with
`deg p < deg n`, forming the remainder tuple `(p mod fᵢ)_{i ∈ s}` of canonical remainders by the
divisors with unit leading coefficients costs at most `len(n)^2 · |s|` operations in `R`. -/
theorem exercise_17_1_2_residues (p : R[X]) (f : ι → R[X]) (s : Finset ι)
    (hunit : FamilyUnitLc f s) (hn : totalDivisor f s ≠ 0) (hrange : InRange p f s) :
    residueStepCost p f s ≤ (polyLen (totalDivisor f s)+1) ^ 2 * (s.card+1) :=
  sorry

/-- Exercise 17.1.2 (2a) (Exercise 3.27 output spec, membership): for `i ∈ s` the listed entry
`p mod f i` is the canonical remainder `unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi)` and belongs to the residue
tuple. -/
theorem exercise_17_1_2_residues_mem (p : R[X]) (f : ι → R[X]) (s : Finset ι)
    (hunit : FamilyUnitLc f s) {i : ι} (hi : i ∈ s) :
    unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi) ∈ residueFamily p f s hunit :=
  sorry

/-- Exercise 17.1.2 (2b) (Exercise 3.27 output spec, congruence): for `i ∈ s` the canonical
remainder is congruent to `p` modulo `f i`, i.e. `f i ∣ p - p mod f i`. -/
theorem exercise_17_1_2_residues_dvd_sub (p : R[X]) (f : ι → R[X]) (s : Finset ι)
    (hunit : FamilyUnitLc f s) {i : ι} (hi : i ∈ s) :
    f i ∣ p - unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi) :=
  sorry

/-- Exercise 17.1.2 (2c) (Exercise 3.27 output spec, degree bound): for `i ∈ s` the canonical
remainder `p mod f i` has degree strictly below `deg(f i)`. -/
theorem exercise_17_1_2_residues_degree_lt (p : R[X]) (f : ι → R[X]) (s : Finset ι)
    (hunit : FamilyUnitLc f s) {i : ι} (hi : i ∈ s) :
    (unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi)).degree < (f i).degree :=
  sorry

/-- Exercise 17.1.2 (3) (polynomial analog of Exercise 3.28): forming the cofactor tuple
`(n / fᵢ)_{i ∈ s}` of the common product `n = ∏_{i ∈ s} f i` by the divisors with unit leading
coefficients costs at most `len(n)^2 · |s|` operations in `R`. -/
theorem exercise_17_1_2_cofactors (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    (hn : totalDivisor f s ≠ 0) :
    cofactorStepCost f s ≤ (polyLen (totalDivisor f s)+1) ^ 2 * (s.card+1) :=
  sorry

/-- Exercise 17.1.2 (3a) (Exercise 3.28 output spec, membership): for `i ∈ s` the listed entry
`n / f i` is the canonical quotient `unitLcDiv n (f i) (hunit.isUnit_leadingCoeff i hi)` and belongs to the cofactor
tuple. -/
theorem exercise_17_1_2_cofactors_mem (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    {i : ι} (hi : i ∈ s) :
    unitLcDiv (totalDivisor f s) (f i) (hunit.isUnit_leadingCoeff i hi) ∈ cofactorFamily f s hunit :=
  sorry

/-- Exercise 17.1.2 (3b) (Exercise 3.28 output spec, exact quotient): for `i ∈ s` the cofactor is
an exact quotient, `f i * (n / f i) = n`. -/
theorem exercise_17_1_2_cofactors_spec (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    {i : ι} (hi : i ∈ s) :
    f i * unitLcDiv (totalDivisor f s) (f i) (hunit.isUnit_leadingCoeff i hi) = totalDivisor f s :=
  sorry

end PolyQuotient

end
