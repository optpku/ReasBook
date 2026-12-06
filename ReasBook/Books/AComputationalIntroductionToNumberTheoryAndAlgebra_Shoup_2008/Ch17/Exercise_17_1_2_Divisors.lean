/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Monic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Algorithm_17_1_2_DivRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen

open Polynomial Finset

/-!
# Divisor families for the polynomial analog of Shoup's Exercises 3.26–3.28

Source `Exercise 17.1.2` asks for the polynomial analogs of Exercises 3.26–3.28: given a family of
divisors `f i` with common product `n = ∏ᵢ f i`, form the product, the remainder tuple
`(p mod fᵢ)ᵢ`, and the cofactor tuple `(n / fᵢ)ᵢ`. This module owns the concrete polynomial data of
that exercise: the §17.1 side condition `lc(fᵢ) ∈ Rˣ`, the common product, the running-product
fold used by the multiplication algorithm, the input range `deg p < deg n`, and the two tuples as
canonical `Finset`s of unit-normalised remainders resp. exact quotients. Division by a divisor with
unit leading coefficient is the existing `unitLcMod`/`unitLcDiv` API of
`Ch17.Algorithm_17_1_2_DivRem`, read off from the monic normalisation `lc(f)⁻¹ • f`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]
variable {ι : Type*} [LinearOrder ι]

/-- The divisor side condition of Exercise 17.1.2, the §17.1 hypothesis `lc(fᵢ) ∈ Rˣ` on every
divisor indexed by `s`. This is strictly weaker than `FamilyMonic`: over `R = ℤ` the divisor
`-X + 1` has unit leading coefficient but is not monic. -/
structure FamilyUnitLc (f : ι → R[X]) (s : Finset ι) : Prop where
  /-- The source side condition `lc(fᵢ) ∈ Rˣ` at each listed index `i ∈ s`. -/
  isUnit_leadingCoeff : ∀ i ∈ s, IsUnit (f i).leadingCoeff

/-- The source side condition `lc(fᵢ) ∈ Rˣ` for every `i ∈ s` is itself a `FamilyUnitLc` datum. -/
def familyUnitLcOfForall (f : ι → R[X]) (s : Finset ι)
    (h : ∀ i ∈ s, IsUnit (f i).leadingCoeff) : FamilyUnitLc f s :=
  ⟨h⟩

/-- The field-wise characterization of `FamilyUnitLc f s`: it holds exactly when every listed
divisor has unit leading coefficient. -/
theorem familyUnitLc_iff (f : ι → R[X]) (s : Finset ι) :
    FamilyUnitLc f s ↔ ∀ i ∈ s, IsUnit (f i).leadingCoeff :=
  sorry

/-- The unit-leading-coefficient condition holds at each listed index. -/
theorem FamilyUnitLc.apply {f : ι → R[X]} {s : Finset ι} (h : FamilyUnitLc f s) {i : ι}
    (hi : i ∈ s) : IsUnit (f i).leadingCoeff :=
  sorry

/-- The specialization of `FamilyUnitLc` to monic divisors. -/
def FamilyMonic (f : ι → R[X]) (s : Finset ι) : Prop :=
  ∀ i ∈ s, (f i).Monic

/-- The unit-leading-coefficient condition is inherited by subfamilies. -/
theorem FamilyUnitLc.mono {f : ι → R[X]} {s t : Finset ι} (h : FamilyUnitLc f s) (ht : t ⊆ s) :
    FamilyUnitLc f t :=
  sorry

/-- A monic family satisfies the unit-leading-coefficient side condition `lc(fᵢ) ∈ Rˣ`. -/
theorem FamilyMonic.toFamilyUnitLc {f : ι → R[X]} {s : Finset ι} (h : FamilyMonic f s) :
    FamilyUnitLc f s :=
  sorry

/-- The common divisor `n = ∏ᵢ f i` of the exercise, the product of the divisor family over `s`. -/
noncomputable def totalDivisor (f : ι → R[X]) (s : Finset ι) : R[X] :=
  ∏ i ∈ s, f i

/-- Defining equation of the common divisor `n = ∏_{i ∈ s} f i`. -/
theorem totalDivisor_def (f : ι → R[X]) (s : Finset ι) :
    totalDivisor f s = ∏ i ∈ s, f i :=
  sorry

/-- The common divisor of a monic family is monic. -/
theorem totalDivisor_monic (f : ι → R[X]) (s : Finset ι) (hmonic : FamilyMonic f s) :
    (totalDivisor f s).Monic :=
  sorry

/-- The common divisor of a monic family is nonzero. -/
theorem totalDivisor_ne_zero [Nontrivial R] (f : ι → R[X]) (s : Finset ι) (hmonic : FamilyMonic f s) :
    totalDivisor f s ≠ 0 :=
  sorry

/-- The common divisor of a `FamilyUnitLc` family is nonzero. -/
theorem totalDivisor_ne_zero_of_unitLc [Nontrivial R] (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    totalDivisor f s ≠ 0 :=
  sorry

/-- Each factor of a family with unit leading coefficients and nonzero product has length at most
`len(n)`, where `n = totalDivisor f s`. -/
theorem polyLen_le_totalDivisor (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    (hn : totalDivisor f s ≠ 0) {i : ι} (hi : i ∈ s) :
    polyLen (f i) ≤ polyLen (totalDivisor f s) :=
  sorry

/-- The running partial products of the multiplication algorithm: starting from `X⁰ = 1`, the fold
multiplies in the factors `f i` in the `Finset.sort` order of `s` and records the partial product
after each step. This owns the actual execution schedule, not just the final product. -/
noncomputable def runningProduct (f : ι → R[X]) (s : Finset ι) : List R[X] :=
  [1] ++ ((s.sort.map f).scanl (fun acc g ↦ acc * g) 1)

/-- Defining equation of the running partial products. -/
theorem runningProduct_def (f : ι → R[X]) (s : Finset ι) :
    runningProduct f s = [1] ++ ((s.sort.map f).scanl (fun acc g ↦ acc * g) 1) :=
  sorry

/-- The partial products list of a nonempty family has one more entry than there are factors. -/
theorem runningProduct_length (f : ι → R[X]) (s : Finset ι) :
    (runningProduct f s).length = s.card + 1 :=
  sorry

/-- The product of an empty family is `X⁰`, so the fold starts at the empty product. -/
theorem runningProduct_empty (f : ι → R[X]) : runningProduct f ∅ = [1] :=
  sorry

/-- The last partial product is the common product `n = ∏_{i ∈ s} f i`. -/
theorem runningProduct_totalDivisor (f : ι → R[X]) (s : Finset ι) :
    (runningProduct f s).getLast? = some (totalDivisor f s) :=
  sorry

/-- Each source divisor divides the common product: `fᵢ ∣ n`. -/
theorem totalDivisor_dvd (f : ι → R[X]) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    f i ∣ totalDivisor f s :=
  sorry

/-- The source's input range `0 ≤ a < n` of Exercise 3.27: `p` has degree below `deg(n)` for
`n = totalDivisor f s`, i.e. `len(p) ≤ len(n)`. -/
def InRange (p : R[X]) (f : ι → R[X]) (s : Finset ι) : Prop :=
  p.natDegree < (totalDivisor f s).natDegree

/-- Characterization of the source's input range in terms of polynomial degrees. -/
theorem InRange_iff (p : R[X]) (f : ι → R[X]) (s : Finset ι) :
    InRange p f s ↔ p.natDegree < (totalDivisor f s).natDegree :=
  sorry

/-- The residue tuple `(p mod fᵢ)_{i ∈ s}`, the polynomial analog of `(a mod n₁, …, a mod n_k)`:
the canonical unit-normalised remainders `unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi)` of the §17.1 division by
`f i`. The unit proof for the index `i` is supplied explicitly so that the tuple is concrete data. -/
noncomputable def residueFamily (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    Finset R[X] :=
  s.attach.image (fun i ↦ unitLcMod p (f i.1) (hunit.isUnit_leadingCoeff i.1 i.2))

/-- Each unit-normalised remainder belongs to the residue tuple. -/
theorem mem_residueFamily (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    {i : ι} (hi : i ∈ s) : unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi) ∈ residueFamily p f s hunit :=
  sorry

/-- Every entry of the residue tuple is the unit-normalised remainder of `p` by one of the
divisors. -/
theorem residueFamily_subset (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    residueFamily p f s hunit ⊆
      s.attach.image (fun i ↦ unitLcMod p (f i.1) (hunit.isUnit_leadingCoeff i.1 i.2)) :=
  sorry

/-- The residue tuple has at most one entry per listed divisor. -/
theorem residueFamily_card_le (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    (residueFamily p f s hunit).card ≤ s.card :=
  sorry

/-- Each listed remainder has degree strictly below its divisor. -/
theorem residueFamily_degree_lt (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    {i : ι} (hi : i ∈ s) :
    (unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi)).degree < (f i).degree :=
  sorry

/-- Each listed remainder is congruent to `p` modulo its divisor. -/
theorem residueFamily_dvd_sub (p : R[X]) (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s)
    {i : ι} (hi : i ∈ s) : f i ∣ p - unitLcMod p (f i) (hunit.isUnit_leadingCoeff i hi) :=
  sorry

/-- The cofactor tuple `(n / fᵢ)_{i ∈ s}` of Exercise 3.28, the exact quotients of the common
product `n = totalDivisor f s` by the divisors `f i` with unit leading coefficient, computed as the
unit-normalised quotient `unitLcDiv n (f i) (hunit.isUnit_leadingCoeff i hi)`. -/
noncomputable def cofactorFamily (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    Finset R[X] :=
  s.attach.image (fun i ↦ unitLcDiv (totalDivisor f s) (f i.1) (hunit.isUnit_leadingCoeff i.1 i.2))

/-- Each cofactor belongs to the cofactor tuple. -/
theorem mem_cofactorFamily (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) {i : ι}
    (hi : i ∈ s) :
    unitLcDiv (totalDivisor f s) (f i) (hunit.isUnit_leadingCoeff i hi) ∈ cofactorFamily f s hunit :=
  sorry

/-- Every entry of the cofactor tuple is the unit-normalised quotient of the common product by one
divisor. -/
theorem cofactorFamily_subset (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) :
    cofactorFamily f s hunit ⊆
      s.attach.image (fun i ↦ unitLcDiv (totalDivisor f s) (f i.1) (hunit.isUnit_leadingCoeff i.1 i.2)) :=
  sorry

/-- For `i ∈ s` the canonical quotient `unitLcDiv n (f i) (hunit.isUnit_leadingCoeff i hi)` is the `i`-th entry of the
cofactor tuple. -/
theorem cofactorFamily_of_index (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) {i : ι}
    (hi : i ∈ s) :
    unitLcDiv (totalDivisor f s) (f i) (hunit.isUnit_leadingCoeff i hi) ∈ cofactorFamily f s hunit :=
  sorry

/-- Each cofactor is an exact quotient: `fᵢ * (n / fᵢ) = n`, with `n / fᵢ` the unit-normalised
quotient. -/
theorem cofactorFamily_mul (f : ι → R[X]) (s : Finset ι) (hunit : FamilyUnitLc f s) {i : ι}
    (hi : i ∈ s) :
    f i * unitLcDiv (totalDivisor f s) (f i) (hunit.isUnit_leadingCoeff i hi) = totalDivisor f s :=
  sorry

end PolyQuotient

end
