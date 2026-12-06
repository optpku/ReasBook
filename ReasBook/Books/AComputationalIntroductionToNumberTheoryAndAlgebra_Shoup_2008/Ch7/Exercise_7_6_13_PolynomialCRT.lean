/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Chinese remainder theorem for polynomial rings

For a commutative ring `R` and coprime ideals `I J`, the coefficientwise Chinese remainder
equivalence `R ⧸ I * J ≃+* (R ⧸ I) × (R ⧸ J)` gives a bundled equivalence
`(R ⧸ I * J)[X] ≃+* (R ⧸ I)[X] × (R ⧸ J)[X]`: apply the coefficient equivalence to every
coefficient and then split a polynomial over a product ring into its coordinate polynomials.
-/

@[expose] public section

open Polynomial

universe u

/-- A ring equivalence from a ring homomorphism together with an explicit inverse map and its two
inverse laws. -/
noncomputable def Polynomial.ofInverse {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S → R)
    (left : Function.LeftInverse g f) (right : Function.RightInverse g f) : R ≃+* S where
  toFun := f
  invFun := g
  left_inv := left
  right_inv := right
  map_mul' := map_mul f
  map_add' := map_add f

/-- Applying a ring equivalence to every coefficient of a polynomial. -/
noncomputable def Polynomial.mapRingEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : R[X] ≃+* S[X] :=
  (Polynomial.toFinsuppIso R).trans
    ((AddMonoidAlgebra.mapRingEquiv ℕ e).trans (Polynomial.toFinsuppIso S).symm)

/-- The class map `R[X] →+* (R ⧸ I)[X]` reducing every coefficient modulo `I`. -/
noncomputable def Polynomial.classMap {R : Type u} [CommRing R] (I : Ideal R) :
    R[X] →+* (R ⧸ I)[X] :=
  Polynomial.mapRingHom (Ideal.Quotient.mk I)

/-- Reducing coefficients of a polynomial class modulo an ideal inclusion `I ≤ J`: the class of
`g` modulo `I` is sent to the class of `g` modulo `J`. -/
noncomputable def Polynomial.mapFactor {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    (R ⧸ I)[X] →+* (R ⧸ J)[X] :=
  Polynomial.mapRingHom (Ideal.Quotient.factor h)

/-- Reducing coefficients of the class of `g : R[X]` from `R ⧸ I` to the larger quotient
`R ⧸ J` gives the class of `g` modulo `J`. -/
theorem Polynomial.mapFactor_classMap {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J)
    (g : R[X]) : mapFactor h (classMap I g) = classMap J g := sorry

/-- The forward map of the polynomial Chinese remainder theorem: reduce every coefficient modulo
`I * J` and split it into its residues modulo `I` and modulo `J`. -/
noncomputable def Polynomial.crtForward {R : Type u} [CommRing R] (I J : Ideal R) :
    (R ⧸ I * J)[X] →+* (R ⧸ I)[X] × (R ⧸ J)[X] :=
  RingHom.prod (mapFactor (Ideal.mul_le_right : I * J ≤ I))
    (mapFactor (Ideal.mul_le_left : I * J ≤ J))

/-- Grouping the two residues modulo `I` and modulo `J` of a coefficient, as a polynomial map
`R[X] →+* ((R ⧸ I) × (R ⧸ J))[X]`. -/
noncomputable def Polynomial.crtCoeffMap {R : Type u} [CommRing R] (I J : Ideal R) :
    R[X] →+* ((R ⧸ I) × (R ⧸ J))[X] :=
  Polynomial.mapRingHom (RingHom.prod (Ideal.Quotient.mk I) (Ideal.Quotient.mk J))

/-- The coefficientwise inverse of the polynomial Chinese remainder theorem: apply the inverse
Chinese remainder map to every coefficient of the given polynomial over `(R ⧸ I) × (R ⧸ J)`. -/
noncomputable def Polynomial.crtInverseCoeff {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : IsCoprime I J) : ((R ⧸ I) × (R ⧸ J))[X] →+* (R ⧸ I * J)[X] :=
  Polynomial.mapRingHom
    (show (R ⧸ I) × (R ⧸ J) →+* R ⧸ I * J from
      (Ideal.quotientMulEquivQuotientProd I J hIJ :
        (R ⧸ I * J) ≃+* (R ⧸ I) × (R ⧸ J)).symm)

/-- The explicit coefficientwise map pairing two polynomials over `R` and `S` into one polynomial
over `R × S`. -/
noncomputable def Polynomial.prodPiInverse (R S : Type u) [CommRing R] [CommRing S] :
    R[X] × S[X] → (R × S)[X] :=
  fun Q ↦ Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Q.1.toFinsupp.coeff.mapRange (fun r ↦ (r, 0)) (by simp) +
      Q.2.toFinsupp.coeff.mapRange (fun s ↦ (0, s)) (by simp)))

/-- Left inverse law for the product-polynomial splitting. -/
theorem Polynomial.prodPi_leftInverse (R S : Type u) [CommRing R] [CommRing S]
    (p : (R × S)[X]) :
    Polynomial.prodPiInverse R S
      (p.map (RingHom.fst R S), p.map (RingHom.snd R S)) = p :=
  by
    apply Polynomial.ext
    intro n
    rw [Polynomial.prodPiInverse, Polynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Polynomial.toFinsupp_apply, Polynomial.toFinsupp_apply,
      Polynomial.coeff_map, Polynomial.coeff_map]
    simp

/-- Right inverse law for the product-polynomial splitting. -/
theorem Polynomial.prodPi_rightInverse (R S : Type u) [CommRing R] [CommRing S]
    (Q : R[X] × S[X]) :
    ((Polynomial.prodPiInverse R S Q).map (RingHom.fst R S),
      (Polynomial.prodPiInverse R S Q).map (RingHom.snd R S)) = Q :=
  by
    rcases Q with ⟨Q₁, Q₂⟩
    apply Prod.ext
    · apply Polynomial.ext
      intro n
      rw [Polynomial.prodPiInverse, Polynomial.coeff_map, Polynomial.coeff]
      rw [Polynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.add_apply]
      simp [Finsupp.mapRange_apply, Polynomial.toFinsupp_apply]
    · apply Polynomial.ext
      intro n
      rw [Polynomial.prodPiInverse, Polynomial.coeff_map, Polynomial.coeff]
      rw [Polynomial.coeff, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.add_apply]
      simp [Finsupp.mapRange_apply, Polynomial.toFinsupp_apply]

/-- The polynomial equivalence `(R × S)[X] ≃+* R[X] × S[X]`, obtained by splitting every
coefficient into its two components. -/
noncomputable def Polynomial.prodPi (R S : Type u) [CommRing R] [CommRing S] :
    (R × S)[X] ≃+* R[X] × S[X] where
  toFun := RingHom.prod (mapRingHom (RingHom.fst R S)) (mapRingHom (RingHom.snd R S))
  invFun := Polynomial.prodPiInverse R S
  left_inv := Polynomial.prodPi_leftInverse R S
  right_inv := Polynomial.prodPi_rightInverse R S
  map_mul' := map_mul _
  map_add' := map_add _

/-- The coefficient stage of the polynomial Chinese remainder theorem: the ring equivalence
`R ⧸ I * J ≃+* (R ⧸ I) × (R ⧸ J)`, applied to every coefficient of a polynomial. -/
noncomputable def Polynomial.coeffCrtEquiv {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : IsCoprime I J) : (R ⧸ I * J)[X] ≃+* ((R ⧸ I) × (R ⧸ J))[X] where
  toFun := Polynomial.mapRingHom (Ideal.quotientMulEquivQuotientProd I J hIJ)
  invFun := Polynomial.mapRingHom (Ideal.quotientMulEquivQuotientProd I J hIJ).symm
  left_inv := sorry
  right_inv := sorry
  map_mul' := map_mul _
  map_add' := map_add _

/-- The concrete forward map `Polynomial.crtForward` of the polynomial Chinese remainder theorem is
bijective: reduction of every coefficient modulo `I * J` followed by the two quotient components is
inverted coefficientwise by `Polynomial.crtInverseCoeff`. -/
theorem Polynomial.crtBijective {R : Type u} [CommRing R] (I J : Ideal R)
    (hIJ : IsCoprime I J) : Function.Bijective (crtForward I J) :=
  sorry

/-- **Chinese remainder theorem for polynomial rings.** For coprime ideals `I J` of a commutative
ring `R`, the polynomial ring over `R ⧸ I * J` is the product of the polynomial rings over
`R ⧸ I` and `R ⧸ J`. The forward map is the concrete `Polynomial.crtForward`, which reduces every
coefficient modulo `I * J` and splits it into its residues modulo `I` and modulo `J`; the inverse
map is the bundled coefficientwise inverse `Polynomial.crtInverseEquiv`. -/
noncomputable def Polynomial.crtQuotientEquiv (R : Type u) [CommRing R] (I J : Ideal R)
    (hIJ : IsCoprime I J) : (R ⧸ I * J)[X] ≃+* (R ⧸ I)[X] × (R ⧸ J)[X] :=
  (Polynomial.coeffCrtEquiv I J hIJ).trans (Polynomial.prodPi (R ⧸ I) (R ⧸ J))

end
