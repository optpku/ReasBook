/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Equal-degree factorization: input data `f = f₁ ⋯ f_r` and the computed factor set

Reusable foundation for `Ch20/Exercise_20_5_2.lean` (source Exercise 20.5.2 in §20.4.2
"Equal degree factorization" of Shoup, *A Computational Introduction to Number Theory and
Algebra*).

The source states the equal-degree factorization problem: given a monic `f ∈ F[X]` of degree
`ℓ > 0` and an integer `k > 0` such that `f = f₁ ⋯ f_r` for distinct monic irreducible polynomials
`f₁, …, f_r`, each of degree `k`, compute these irreducible factors of `f`; the value of `r` is
determined by `r = ℓ / k`.

This module owns both sides of the problem as concrete data:

* `EdFComplexity.EqualDegreeInput f ℓ k r` is the source input. Its factor set
  `factors : Finset F[X]` is the source's distinct `f₁, …, f_r`; the structure records `k > 0`,
  `0 < ℓ`, `f.Monic`, `f.natDegree = ℓ`, `r * k = ℓ`, the product `f₁ ⋯ f_r = f`,
  `factors.card = r`, and the pointwise monic/irreducible/common-degree-`k` conditions.
* `EdFComplexity.EqualDegreeFactorization I` is the computed output for that input: a finite set
  `carrier` identified with the input's `f₁, …, f_r`, whose product is `f` and all of whose
  members are monic and irreducible of degree `k`.

The source identity `r = ℓ / k` is `EqualDegreeInput.natDegree_div`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

/-- Exercise 20.5.2 (input data): `f ∈ F[X]` is monic of degree `ℓ > 0`, `k > 0`, `r * k = ℓ`, and
`f = f₁ ⋯ f_r` is a product of `r` distinct monic irreducible polynomials of common degree `k`,
modelled by the finite set `factors : Finset F[X]`.

The carrier `factors` is concrete data; the remaining fields are `Prop`-valued conditions. A
`Finset` is duplicate-free by definition, so the source's "distinct" condition is built in. -/
structure EqualDegreeInput (f : F[X]) (ℓ k r : ℕ) where
  /-- The source's distinct factors `f₁, …, f_r`. -/
  factors : Finset F[X]
  /-- The source's hypothesis `k > 0`. -/
  k_pos : 0 < k
  /-- The source's hypothesis `ℓ > 0`. -/
  ℓ_pos : 0 < ℓ
  /-- The source's hypothesis that `f` is monic. -/
  monic : f.Monic
  /-- The source's hypothesis `deg f = ℓ`. -/
  natDegree : f.natDegree = ℓ
  /-- The source's relation `r = ℓ / k`, stated multiplicatively. -/
  card_mul : r * k = ℓ
  /-- The multiplication `f₁ ⋯ f_r = f`. -/
  prod : factors.prod (fun g ↦ g) = f
  /-- The family `f₁, …, f_r` has exactly `r` members. -/
  card : factors.card = r
  /-- The source's "monic", "irreducible", and "each of degree `k`". -/
  factor_spec : ∀ g ∈ factors, g.Monic ∧ Irreducible g ∧ g.natDegree = k

/-- The source's `f` is nonzero, which follows from `f.Monic` and `deg f = ℓ > 0`. -/
theorem EqualDegreeInput.ne_zero {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    f ≠ 0 :=
  sorry

/-- Exercise 20.5.2 (input constructor): build the source input data from an explicit finite factor
set `H` with product `f`, cardinality `r`, and members that are monic, irreducible, of degree `k`. -/
def EqualDegreeInput.ofFactors (f : F[X]) (ℓ k r : ℕ) (H : Finset F[X])
    (hk : 0 < k) (hℓ : 0 < ℓ) (hf : f.Monic) (hdeg : f.natDegree = ℓ) (hrk : r * k = ℓ)
    (hprod : H.prod (fun g ↦ g) = f) (hcard : H.card = r)
    (hdegH : ∀ g ∈ H, g.natDegree = k) (hmonicH : ∀ g ∈ H, g.Monic)
    (hirrH : ∀ g ∈ H, Irreducible g) : EqualDegreeInput f ℓ k r where
  factors := H
  k_pos := hk
  ℓ_pos := hℓ
  monic := hf
  natDegree := hdeg
  card_mul := hrk
  prod := hprod
  card := hcard
  factor_spec := fun g hg ↦ ⟨hmonicH g hg, hirrH g hg, hdegH g hg⟩

omit [DecidableEq F[X]] in
/-- The source's factor set has cardinality `r`. -/
theorem EqualDegreeInput.card_factors {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    I.factors.card = r :=
  I.card

omit [DecidableEq F[X]] in
/-- The source's factor set multiplies to `f`: `f₁ ⋯ f_r = f`. -/
theorem EqualDegreeInput.prod_factors {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    I.factors.prod (fun g ↦ g) = f :=
  I.prod

omit [DecidableEq F[X]] in
/-- The source's "monic" condition on each factor `fᵢ`. -/
theorem EqualDegreeInput.mem_monic {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r)
    {g : F[X]} (hg : g ∈ I.factors) : g.Monic :=
  (I.factor_spec g hg).1

omit [DecidableEq F[X]] in
/-- The source's "irreducible" condition on each factor `fᵢ`. -/
theorem EqualDegreeInput.mem_irreducible {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r)
    {g : F[X]} (hg : g ∈ I.factors) : Irreducible g :=
  (I.factor_spec g hg).2.1

omit [DecidableEq F[X]] in
/-- The source's "each of degree `k`" condition on each factor `fᵢ`. -/
theorem EqualDegreeInput.mem_natDegree {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r)
    {g : F[X]} (hg : g ∈ I.factors) : g.natDegree = k :=
  (I.factor_spec g hg).2.2

/-- The degree computation behind the source's `r = ℓ / k`: since the `r` distinct monic factors
of `f` each have degree `k`, `deg f = r * k`, hence `ℓ / k = r`. -/
theorem EqualDegreeInput.natDegree_div {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    f.natDegree / k = r :=
  sorry

/-- EqualDegreeFactorization (Exercise 20.5.2 output): the output of the program run on the
source input `I : EqualDegreeInput f ℓ k r`. Its carrier is the computed factor set, tied to the
source factor set by `factors_eq : carrier = I.factors`; the remaining fields record that the
factors multiply to `f` and are the monic irreducible factors of common degree `k`. -/
structure EqualDegreeFactorization {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) where
  /-- The computed set of irreducible factors of `f`. -/
  carrier : Finset F[X]
  /-- The computed set is the source's factor set `f₁, …, f_r` of the input data. -/
  factors_eq : carrier = I.factors
  /-- The product `∏_{g ∈ carrier} g = f`. -/
  prod : carrier.prod (fun g ↦ g) = f
  /-- Every computed factor is monic. -/
  monic : ∀ g ∈ carrier, g.Monic
  /-- Every computed factor is irreducible. -/
  irreducible : ∀ g ∈ carrier, Irreducible g
  /-- Every computed factor has degree `k`. -/
  natDegree : ∀ g ∈ carrier, g.natDegree = k

/-- Structure companion (the structure floor): build the output of an equal-degree factorization
run for the input `I` from an explicit carrier together with a proof that it is the source's factor
set and the pointwise factor conditions. -/
def EqualDegreeFactorization.ofCarrier {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r)
    (H : Finset F[X]) (hH : H = I.factors) (hprod : H.prod (fun g ↦ g) = f)
    (hmonic : ∀ g ∈ H, g.Monic) (hirr : ∀ g ∈ H, Irreducible g)
    (hdeg : ∀ g ∈ H, g.natDegree = k) : EqualDegreeFactorization I where
  carrier := H
  factors_eq := hH
  prod := hprod
  monic := hmonic
  irreducible := hirr
  natDegree := hdeg

omit [DecidableEq F[X]] in
/-- The carrier of the computed output is the input's source factor set. -/
theorem EqualDegreeFactorization.carrier_eq {f : F[X]} {ℓ k r : ℕ} {I : EqualDegreeInput f ℓ k r}
    (E : EqualDegreeFactorization I) : E.carrier = I.factors :=
  E.factors_eq

omit [DecidableEq F[X]] in
/-- Spec companion: the carrier of a computed output multiplies to `f`. -/
theorem EqualDegreeFactorization.prod_eq {f : F[X]} {ℓ k r : ℕ} {I : EqualDegreeInput f ℓ k r}
    (E : EqualDegreeFactorization I) : E.carrier.prod (fun g ↦ g) = f :=
  E.prod

omit [DecidableEq F[X]] in
/-- Spec companion: the computed output has exactly `r = ℓ / k` factors. -/
theorem EqualDegreeFactorization.card_eq {f : F[X]} {ℓ k r : ℕ} {I : EqualDegreeInput f ℓ k r}
    (E : EqualDegreeFactorization I) : E.carrier.card = r := by
  rw [E.carrier_eq]
  exact I.card_factors

omit [DecidableEq F[X]] in
/-- Spec companion: every computed factor is monic. -/
theorem EqualDegreeFactorization.mem_monic {f : F[X]} {ℓ k r : ℕ} {I : EqualDegreeInput f ℓ k r}
    (E : EqualDegreeFactorization I) {g : F[X]} (hg : g ∈ E.carrier) : g.Monic :=
  E.monic g hg

omit [DecidableEq F[X]] in
/-- Spec companion: every computed factor is irreducible. -/
theorem EqualDegreeFactorization.mem_irreducible {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (E : EqualDegreeFactorization I) {g : F[X]}
    (hg : g ∈ E.carrier) : Irreducible g :=
  E.irreducible g hg

omit [DecidableEq F[X]] in
/-- Spec companion (equal-degree condition): every computed factor has degree `k`. -/
theorem EqualDegreeFactorization.mem_natDegree {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (E : EqualDegreeFactorization I) {g : F[X]}
    (hg : g ∈ E.carrier) : g.natDegree = k :=
  E.natDegree g hg

omit [DecidableEq F[X]] in
/-- Spec companion: the members of the computed carrier are exactly the source's `f₁, …, f_r`. -/
theorem EqualDegreeFactorization.mem_carrier_iff {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (E : EqualDegreeFactorization I) {g : F[X]} :
    g ∈ E.carrier ↔ g ∈ I.factors :=
  sorry

/-- The canonical computed output on the source input: the equal-degree factorization whose
factors are exactly the source's `f₁, …, f_r`, with all output conditions read off from `I`. -/
def EqualDegreeFactorization.ofInput {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    EqualDegreeFactorization I :=
  ofCarrier I I.factors rfl I.prod (fun _ hg ↦ I.mem_monic hg)
    (fun _ hg ↦ I.mem_irreducible hg) (fun _ hg ↦ I.mem_natDegree hg)

end EdFComplexity
