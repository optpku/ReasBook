/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Zero sets and fraction-ring images of bivariate polynomials

For a field `F` and `g, h ∈ F[X,Y]`, this module provides the concrete zero set
`V(g,h) ⊆ F × F`, the relative-primality predicate `RelativelyPrime`, and the images of a
bivariate polynomial in `F(X)[Y]` and `F(Y)[X]` used by Exercise 16.17.30.

The evaluation bridges `fractionalize_aeval` and `fractionalizeSwap_aeval` express the
two-variable specialization at a point `(a, b) ∈ F × F` using `MvPolynomial.finSuccEquiv` and
`Polynomial.map` of a `MvPolynomial.eval`, then evaluating the resulting univariate
polynomial.
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial

namespace Ch16

universe u

/-- `g` and `h` are relatively prime, i.e. every common divisor is a unit (Shoup, Definition
16.17.2); this is Mathlib's `IsRelPrime`. -/
def RelativelyPrime {F : Type u} [Field F] (g h : MvPolynomial (Fin 2) F) : Prop :=
  IsRelPrime g h

/-- Relative primality of two bivariate polynomials unfolds to Mathlib's `IsRelPrime`. -/
theorem relativelyPrime_iff {F : Type u} [Field F] (g h : MvPolynomial (Fin 2) F) :
    RelativelyPrime g h ↔ IsRelPrime g h :=
  sorry

/-- A Bézout identity in `F[X,Y]` implies relative primality of the two polynomials. -/
theorem relativelyPrime_of_isCoprime {F : Type u} [Field F] {g h : MvPolynomial (Fin 2) F}
    (hgh : IsCoprime g h) : RelativelyPrime g h :=
  sorry

/-- The common zero set `V(g,h) ⊆ F × F` of two bivariate polynomials. -/
def zeroSet {F : Type u} [Field F] (g h : MvPolynomial (Fin 2) F) : Set (F × F) :=
  {p | eval ![p.1, p.2] g = 0 ∧ eval ![p.1, p.2] h = 0}

/-- Membership in `V(g,h)`: a point lies in the common zero set exactly when both polynomials
evaluate to zero there. -/
theorem mem_zeroSet {F : Type u} [Field F] {g h : MvPolynomial (Fin 2) F} {p : F × F} :
    p ∈ zeroSet g h ↔ eval ![p.1, p.2] g = 0 ∧ eval ![p.1, p.2] h = 0 :=
  sorry

/-- The zero set of `g` and `h` is the ideal-theoretic zero locus of the ideal they generate. -/
theorem zeroSet_eq_zeroLocus {F : Type u} [Field F] (g h : MvPolynomial (Fin 2) F) :
    zeroSet g h = {p | (![p.1, p.2] : Fin 2 → F) ∈ MvPolynomial.zeroLocus F (Ideal.span {g, h})} :=
  sorry

/-- The coefficientwise image of `g ∈ F[X,Y]` in `F(X)[Y]`. -/
def fractionalize {F : Type u} [Field F] (g : MvPolynomial (Fin 2) F) :
    Polynomial (FractionRing (MvPolynomial (Fin 1) F)) :=
  Polynomial.map (algebraMap _ _) (MvPolynomial.finSuccEquiv F 1 g)

/-- The coefficientwise image of `g ∈ F[X,Y]` in `F(Y)[X]`. -/
def fractionalizeSwap {F : Type u} [Field F] (g : MvPolynomial (Fin 2) F) :
    Polynomial (FractionRing (MvPolynomial (Fin 1) F)) :=
  fractionalize (MvPolynomial.rename (Equiv.swap 0 1) g)

/-- Specializing the `F(X)[Y]`-image at `Y = b`, after specializing its `F(X)`-coefficients at
`X = a`, agrees with applying `finSuccEquiv` to `g`, specializing the `F[X]`-coefficients at
`X = a`, and then evaluating at `b`. -/
theorem fractionalize_aeval {F : Type u} [Field F] {g : MvPolynomial (Fin 2) F}
    (a b : F) :
    Polynomial.eval₂ (RingHom.id _)
        ((algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)))
          (MvPolynomial.C b)) (fractionalize g) =
      algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
        (Polynomial.eval (algebraMap F (MvPolynomial (Fin 1) F) b)
          (Polynomial.map
            (MvPolynomial.eval₂Hom (algebraMap F (MvPolynomial (Fin 1) F))
              (fun _ : Fin 1 ↦ (algebraMap F (MvPolynomial (Fin 1) F)) a))
            (MvPolynomial.finSuccEquiv F 1 g))) :=
  sorry

/-- Specializing the `F(Y)[X]`-image at `X = a`, after specializing its `F(Y)`-coefficients at
`Y = b`, agrees with applying `finSuccEquiv` to the coordinate swap of `g`, specializing the
`F[Y]`-coefficients at `Y = b`, and then evaluating at `a`. -/
theorem fractionalizeSwap_aeval {F : Type u} [Field F] {g : MvPolynomial (Fin 2) F}
    (a b : F) :
    Polynomial.eval₂ (RingHom.id _)
        ((algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)))
          (MvPolynomial.C a)) (fractionalizeSwap g) =
      algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
        (Polynomial.eval (algebraMap F (MvPolynomial (Fin 1) F) a)
          (Polynomial.map
            (MvPolynomial.eval₂Hom (algebraMap F (MvPolynomial (Fin 1) F))
              (fun _ : Fin 1 ↦ (algebraMap F (MvPolynomial (Fin 1) F)) b))
            (MvPolynomial.finSuccEquiv F 1
              (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g)))) :=
  sorry

/-- The `F(X)[Y]`-specialization at `Y = b` of the image of `g`, followed by applying the
structure map `F[X] ⟶ F(X)`, is the structure map applied to the common value `g(a,b)`. -/
theorem fractionalize_aeval_eval {F : Type u} [Field F] {g : MvPolynomial (Fin 2) F}
    (a b : F) :
    Polynomial.eval₂ (RingHom.id _)
        ((algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)))
          (MvPolynomial.C b)) (fractionalize g) =
      algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
        (MvPolynomial.C (eval ![a, b] g)) :=
  sorry

/-- The `F(Y)[X]`-specialization at `X = a` of the image of `g`, followed by applying the
structure map `F[Y] ⟶ F(Y)`, is the structure map applied to the common value `g(a,b)`. -/
theorem fractionalizeSwap_aeval_eval {F : Type u} [Field F] {g : MvPolynomial (Fin 2) F}
    (a b : F) :
    Polynomial.eval₂ (RingHom.id _)
        ((algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)))
          (MvPolynomial.C a)) (fractionalizeSwap g) =
      algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F))
        (MvPolynomial.C (eval ![a, b] g)) :=
  sorry

end Ch16
