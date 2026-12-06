/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Exercise_13_5_5_IdealPi
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Exercise 13.5.5: dimension theory for modules over nontrivial rings

Shoup, **Exercise 13.5.5** (Exercise 13.23, section 13.5, "Vector spaces and dimension"):
for a commutative ring `R`, vectors `α₁,…,α_m` in `R^{×n}` and an ideal `I ⊆ R`:

(a) if the `α_i` span `R^{×n}`, every element of `I^{×n}` is an `I`-coefficient combination
of the `α_i`;
(b) if `m > n` and `I` is maximal, some `R`-combination of the `α_i` with a coefficient
outside `I` lies in `I^{×n}`;
(c) hence the `α_i` with `m > n` are never a basis of `R^{×n}`;
(d) hence any two bases of an `R`-module have the same size.

Here `R^{×n}` is the free module `Fin n → R` and `I^{×n}` is the kernel of the
componentwise reduction map `CoordinatewiseIdealPower.idealPi I n`, which equals
`Submodule.span R (I : Set R) • ⊤` (`CoordinatewiseIdealPower.ker_idealPi_eq_ideal_smul`,
owned by `Ch13.Exercise_13_5_5_IdealPi`). Coefficient combinations are finite sums
`∑ i ∈ s, c i • α i`; the coefficients in (a) are taken in the ideal `I` itself, and in (b)/(c)
the matrices are reduced componentwise modulo the maximal ideal `I`, so the relevant data lives
over the residue field `R ⧸ I` of the nontrivial ring `R`.
-/

public section

universe u uι uκ w w'

open CoordinatewiseIdealPower Module Cardinal

namespace Exercise1355

variable {R : Type u} [CommRing R]

/-- Exercise 13.5.5 (1): let `α : Fin m → Fin n → R` be elements of `R^{×n}` spanning
`R^{×n}`, and let `I` be an ideal of `R`. Then every element `x` of `I^{×n}` is an
`I`-coefficient combination `∑ i, c i • α i` of the spanning family, with every coefficient
`c i` lying in `I`. -/
theorem exercise_13_5_5_transport {n m : ℕ} (I : Ideal R) (α : Fin m → Fin n → R)
    (hspan : Submodule.span R (Set.range α) = ⊤) :
    ∀ x : Fin n → R, (∀ j, x j ∈ I) →
      ∃ c : Fin m → R, (∀ i, c i ∈ I) ∧ ∑ i, c i • α i = x := sorry

/-- Finite-sum form of Exercise 13.5.5 (1): every element `x` of `I^{×n}` is an
`I`-coefficient finite combination `∑ j ∈ s, (c j : R) • α j` of a spanning family,
with every coefficient `c j` in `I`. -/
theorem exercise_13_5_5_transport_finset {n m : ℕ} (I : Ideal R) (α : Fin m → Fin n → R)
    (hspan : Submodule.span R (Set.range α) = ⊤) {x : Fin n → R} (hx : ∀ j, x j ∈ I) :
    ∃ (s : Finset (Fin m)) (c : Fin m → I), ∑ j ∈ s, (c j : R) • α j = x := sorry

/-- Exercise 13.5.5 (2): let `R` be nontrivial, let `I` be a maximal ideal of `R`, let
`α : Fin m → Fin n → R` be elements of `R^{×n}` and suppose `n < m`. Then there are
coefficients `c₁,…,c_m ∈ R`, not all in `I`, with `∑ i, c i • α i ∈ I^{×n}`, i.e. all
coordinates of the combination lie in `I`. -/
theorem exercise_13_5_5_relation [Nontrivial R] {n m : ℕ} (I : Ideal R)
    (hI : I.IsMaximal) (hmn : n < m) (α : Fin m → Fin n → R) :
    ∃ c : Fin m → R,
      (∃ i, c i ∉ I) ∧ ∑ i, c i • α i ∈ Submodule.pi Set.univ fun _ : Fin n ↦ I := sorry

/-- Exercise 13.5.5 (3): if `n < m`, there is no basis of `R^{×n} = Fin n → R` indexed by
`Fin m`. -/
theorem exercise_13_5_5_no_basis_of_lt [Nontrivial R] {n m : ℕ} (hmn : n < m) :
    IsEmpty (Basis (Fin m) R (Fin n → R)) := sorry

/-- Exercise 13.5.5 (4): any two bases of a module `M` over a nontrivial commutative ring `R`
have index types of the same (lifted) cardinality; this reuses the canonical invariant
basis number theorem `mk_eq_mk_of_basis`. -/
theorem exercise_13_5_5_basis_card_eq [Nontrivial R] {M : Type w} [AddCommMonoid M]
    [Module R M] {ι : Type uι} {κ : Type uκ} (b : Basis ι R M) (b' : Basis κ R M) :
    lift.{uκ} #ι = lift.{uι} #κ := sorry

end Exercise1355
