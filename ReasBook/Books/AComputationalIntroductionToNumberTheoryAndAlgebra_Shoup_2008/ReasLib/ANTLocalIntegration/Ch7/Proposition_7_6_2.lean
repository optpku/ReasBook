/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Proposition 7.6.2: the quotient `E = R[X]/(f)` as `R[ξ]`

Shoup's Proposition 7.6.2 (displayed as Example 7.55) studies, for a commutative ring `R`,
a polynomial `f ∈ R[X]` of degree `ℓ > 0` with unit leading coefficient, the quotient
`E := R[X]/(f)` and the class `ξ := [X]_f`, writing `g(ξ) = AdjoinRoot.mk f g`. The formal
counterparts are mathlib's `AdjoinRoot f := R[X] ⧸ span {f}`, `AdjoinRoot.mk f`, and
`AdjoinRoot.root f`.

The claims are recorded atomically:
(1) `E = R[ξ]`, i.e. `Algebra.adjoin R {root f} = ⊤`;
(2) every element of `E` has a unique representative of degree `< deg f`, through the
    degree-bound submodule `Polynomial.degreeLT R f.natDegree`;
(3) `g(ξ) = h(ξ)` iff `g ≡ h (mod f)`, i.e. `f ∣ g - h` (equivalently `g - h ∈ span {f}`);
(4) `ξ` is a root of `f`.
-/

open Polynomial

public section

namespace Ch7

/-- Concrete data of clause (2) of Proposition 7.6.2: the monic normalization of `f` with unit
leading coefficient, namely the scalar multiple `u⁻¹ • f` where `u` is the unit of
`f.leadingCoeff`. This is the modulus through which the division underpinning the degree-bound
representative of clause (2) is performed, and it realizes the source's monic modulus of the same
degree as `f`. `IsUnit.unit` is a noncomputable choice of the inverse unit. -/
noncomputable def proposition_7_6_2_monicPart {R : Type u} [CommRing R] (f : Polynomial R)
    (hunit : IsUnit f.leadingCoeff) : Polynomial R :=
  hunit.unit⁻¹ • f

/-- Helper for Proposition 7.6.2 (2): the monic normalization
`proposition_7_6_2_monicPart f hunit` of `f` is monic. -/
theorem proposition_7_6_2_monicPart_monic {R : Type u} [CommRing R] (f : Polynomial R)
    (hunit : IsUnit f.leadingCoeff) : (proposition_7_6_2_monicPart f hunit).Monic :=
  sorry

/-- Helper for Proposition 7.6.2 (2): in the standing situation `0 < deg f` with `leadingCoeff f`
a unit, the monic normalization `u⁻¹ • f` of `f` has the same natural degree as `f`, so the
degree bound `< deg f` of the source coincides with the bound for the monic modulus. -/
theorem proposition_7_6_2_natDegree_normalized {R : Type u} [CommRing R] (f : Polynomial R)
    (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff) :
    (proposition_7_6_2_monicPart f hunit).natDegree = f.natDegree :=
  sorry

/-- Helper for Proposition 7.6.2 (2): the monic normalization of `f` divides `f`, since
`f = u • (u⁻¹ • f)` for the unit `u` of `f.leadingCoeff`. This converts congruence modulo the
monic modulus into congruence modulo `f`. -/
theorem proposition_7_6_2_monicPart_dvd {R : Type u} [CommRing R] (f : Polynomial R)
    (hunit : IsUnit f.leadingCoeff) :
    proposition_7_6_2_monicPart f hunit ∣ f :=
  sorry

/-- Concrete data of clause (2) of Proposition 7.6.2: for `f` with unit leading coefficient, a
degree-bound representative of `g` modulo `f`, obtained as the remainder of `g` modulo the
monic normalization `proposition_7_6_2_monicPart f hunit` of `f`. Its noncomputable use of
classical choice only selects the monic-scaling unit; the representative itself is the explicit
polynomial `g %ₘ proposition_7_6_2_monicPart f hunit`.
The congruence `f ∣ g - degreeLTRepr f hunit g` and the degree bound are stated separately in
`proposition_7_6_2_degreeLTRepr_spec` and `proposition_7_6_2_degreeLTRepr_mem_degreeLT`. -/
noncomputable def proposition_7_6_2_degreeLTRepr {R : Type u} [CommRing R] (f : Polynomial R)
    (hunit : IsUnit f.leadingCoeff) (g : Polynomial R) : Polynomial R :=
  g %ₘ (proposition_7_6_2_monicPart f hunit)

/-- Specification of the degree-bound representative data of Proposition 7.6.2 (2): the
representative `degreeLTRepr f hunit g` is congruent to `g` modulo `f`. -/
theorem proposition_7_6_2_degreeLTRepr_spec {R : Type u} [CommRing R] (f : Polynomial R)
    (hunit : IsUnit f.leadingCoeff) (g : Polynomial R) :
    f ∣ g - proposition_7_6_2_degreeLTRepr f hunit g :=
  sorry

/-- Specification of the degree-bound representative data of Proposition 7.6.2 (2): the
representative `degreeLTRepr f hunit g` has degree less than `deg f`, i.e. it lies in
`Polynomial.degreeLT R f.natDegree`. -/
theorem proposition_7_6_2_degreeLTRepr_mem_degreeLT {R : Type u} [CommRing R]
    (f : Polynomial R) (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff) (g : Polynomial R) :
    proposition_7_6_2_degreeLTRepr f hunit g ∈ Polynomial.degreeLT R f.natDegree :=
  sorry

/-- **Proposition 7.6.2** (1): `E = R[ξ]`, the class `ξ = root f` generates the quotient
`E = AdjoinRoot f` as an `R`-algebra. Generation holds for every `f`, via
`AdjoinRoot.adjoinRoot_eq_top`; the source's unit-leading-coefficient standing assumption is
recorded on clause (2), where it is needed. -/
theorem proposition_7_6_2_adjoin_root {R : Type u} [CommRing R] (f : Polynomial R) :
    Algebra.adjoin R ({AdjoinRoot.root f} : Set (AdjoinRoot f)) = ⊤ :=
  sorry

/-- A unit leading coefficient gives a unique reduced representative of each residue class. -/
theorem proposition_7_6_2_existsUnique_representative {R : Type u} [CommRing R]
    (f : Polynomial R) (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff)
    (x : AdjoinRoot f) :
    ∃! g : Polynomial.degreeLT R f.natDegree, x = AdjoinRoot.mk f (g : Polynomial R) :=
  sorry

/-- **Proposition 7.6.2** (3): for `g h ∈ R[X]`, the classes `g(ξ)` and `h(ξ)` agree in `E` if and
only if `g ≡ h (mod f)`, i.e. `f ∣ g - h`. -/
theorem proposition_7_6_2_mk_eq_iff_dvd_sub {R : Type u} [CommRing R] (f g h : Polynomial R) :
    AdjoinRoot.mk f g = AdjoinRoot.mk f h ↔ f ∣ g - h :=
  sorry

/-- **Proposition 7.6.2** (3): congruence form of clause (3), `g ≡ h (mod f)` stated as the ideal
membership `g - h ∈ Ideal.span {f}`. -/
theorem proposition_7_6_2_mk_eq_iff_mem_span {R : Type u} [CommRing R] (f g h : Polynomial R) :
    AdjoinRoot.mk f g = AdjoinRoot.mk f h ↔ g - h ∈ Ideal.span {f} :=
  sorry

/-- Specialization when the quotient is a domain. -/
theorem proposition_7_6_2_existsUnique_representative_of_isDomain {R : Type u} [CommRing R]
    (f : Polynomial R) (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff)
    [IsDomain (AdjoinRoot f)] (x : AdjoinRoot f) :
    ∃! g : Polynomial.degreeLT R f.natDegree, x = AdjoinRoot.mk f (g : Polynomial R) :=
  sorry

/-- Remainder uniqueness makes the residue map injective on reduced polynomials. -/
theorem proposition_7_6_2_mk_degreeLT_injective {R : Type u} [CommRing R]
    (f : Polynomial R) (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff) :
    Function.Injective fun g : Polynomial.degreeLT R f.natDegree ↦
      AdjoinRoot.mk f (g : Polynomial R) :=
  sorry

/-- Companion of Proposition 7.6.2 (2): every class in `AdjoinRoot f` has a degree-bound
representative, i.e. the restriction of `AdjoinRoot.mk f` to `Polynomial.degreeLT R f.natDegree`
is surjective; this is the existence half of clause (2), valid under the standing hypotheses
`0 < f.degree` and `IsUnit f.leadingCoeff` only. -/
theorem proposition_7_6_2_mk_degreeLT_surjective {R : Type u} [CommRing R]
    (f : Polynomial R) (hdeg : 0 < f.degree) (hunit : IsUnit f.leadingCoeff) :
    Function.Surjective fun g : Polynomial.degreeLT R f.natDegree ↦
      AdjoinRoot.mk f (g : Polynomial R) :=
  sorry

/-- **Proposition 7.6.2** (4): `ξ = [X]_f` is a root of `f`. Since `IsRoot p a` is by definition
`eval a p = 0` and the coefficient map is `AdjoinRoot.of f : R →+* AdjoinRoot f`, this says
`eval (root f) (f.map (AdjoinRoot.of f)) = 0`, i.e. `f(ξ) = 0` in `E`. -/
theorem proposition_7_6_2_isRoot_root {R : Type u} [CommRing R] (f : Polynomial R) :
    IsRoot (f.map (AdjoinRoot.of f)) (AdjoinRoot.root f) :=
  sorry

end Ch7

end
