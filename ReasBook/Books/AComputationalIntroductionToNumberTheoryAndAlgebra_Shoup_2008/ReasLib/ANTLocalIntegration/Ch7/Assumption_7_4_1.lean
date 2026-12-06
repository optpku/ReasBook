/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_5
public import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Assumption 7.4.1: weakening the integral-domain hypothesis of Theorem 7.4.5

Shoup, §7.2.3 "Polynomial evaluation", after Theorem 7.13 (project Theorem 7.4.5). The
integral-domain hypothesis of the distinct-roots theorem can be weakened: the only property of the
coefficient ring that is actually used is that `x - y` is a non-zero divisor for distinct elements
`x, y` of the root family.

The distinct family `x₁, …, x_k` is encoded as a `Finset R`, so distinctness is automatic and the
product `∏_{x ∈ s} (X - x)` is order-free. The coefficient ring is a commutative ring `R` with no
domain or no-zero-divisor assumption; the pairwise regularity condition is the explicit hypothesis
`hreg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y)`. The divisibility ↔ roots equivalence holds
for every `g ∈ R[X]`, as in Theorem 7.4.5. All theorem bodies are `:= sorry`: this is the
statement stage.
-/

public section

universe u

namespace Ch7

/-- Assumption 7.4.1. In Theorem 7.4.5 the integral-domain hypothesis on the coefficient ring may be
weakened: it suffices that `xᵢ - xⱼ` is a non-zero divisor for all `i ≠ j`. Over an arbitrary
commutative ring `R`, with the pairwise difference-regularity hypothesis
`hreg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y)`, the distinct-roots characterization holds
in both directions for every `g ∈ R[X]`:

`(∀ x ∈ s, g.IsRoot x) ↔ (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g`.

The regularity hypothesis is needed: the bare equivalence without `hreg` fails (e.g. `R = ZMod 4`,
`s = {0, 2}`). The integral-domain case is discharged from `hreg` by
`assumption_7_4_1_regular_of_isDomain`, recovering Theorem 7.4.5. No `g ≠ 0` hypothesis is needed:
the backward direction is valid at `g = 0`, where every element of `s` is a root. -/
theorem assumption_7_4_1_roots_iff_prod_dvd {R : Type u} [CommRing R]
    (g : Polynomial R) (s : Finset R)
    (hreg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y)) :
    (∀ x ∈ s, g.IsRoot x) ↔ (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g :=
  sorry

/-- Companion of Assumption 7.4.1 (forward direction): over a commutative ring `R`, if `x - y` is
regular for all distinct `x, y ∈ s` and every element of `s` is a root of `g`, then
`∏_{x ∈ s} (X - x)` divides `g`. -/
theorem assumption_7_4_1_prod_dvd_of_roots {R : Type u} [CommRing R]
    (g : Polynomial R) (s : Finset R)
    (hreg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y))
    (h : ∀ x ∈ s, g.IsRoot x) :
    (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g :=
  sorry

/-- Companion of Assumption 7.4.1 (backward direction): over a commutative ring `R` with pairwise
difference regularity on `s`, if `∏_{x ∈ s} (X - x)` divides `g`, then every element of `s` is a
root of `g`. Valid for every `g ∈ R[X]`, including `g = 0`. -/
theorem assumption_7_4_1_roots_of_prod_dvd {R : Type u} [CommRing R]
    (g : Polynomial R) (s : Finset R)
    (hreg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y))
    (h : (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g) :
    ∀ x ∈ s, g.IsRoot x :=
  sorry

/-- Companion of Assumption 7.4.1 (domain bridge): in an integral domain, distinct elements
`x, y ∈ s` have `x - y ≠ 0`, hence `x - y` is regular; this discharges `hreg` and recovers
`Ch7.theorem_7_4_5_roots_iff_prod_dvd`. -/
theorem assumption_7_4_1_regular_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (s : Finset R) : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsRegular (x - y) :=
  sorry

end Ch7

-- Canonical reuse and domain specialization of the weakened statement:
#check @Ch7.assumption_7_4_1_roots_iff_prod_dvd
#check @Ch7.assumption_7_4_1_roots_of_prod_dvd
#check @Ch7.theorem_7_4_5_roots_iff_prod_dvd
#check @Polynomial.dvd_iff_isRoot
#check @Multiset.prod_X_sub_C_dvd_iff_le_roots

end
