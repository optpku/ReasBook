/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem unique_canonical_representative {R : Type*} [CommRing R] [Nontrivial R]
    (f : R[X]) (hf : f ≠ 0) (hu : IsUnit f.leadingCoeff) (a : AdjoinRoot f) :
    ∃! g : R[X], g.degree < f.degree ∧ AdjoinRoot.mk f g = a := by sorry
noncomputable def canonicalRepresentative {R : Type*} [CommRing R] [Nontrivial R]
    (f : R[X]) (hf : f ≠ 0) (hu : IsUnit f.leadingCoeff) (a : AdjoinRoot f) : R[X] :=
  Classical.choose (unique_canonical_representative f hf hu a)
theorem canonicalRepresentative_spec {R : Type*} [CommRing R] [Nontrivial R]
    (f : R[X]) (hf : f ≠ 0) (hu : IsUnit f.leadingCoeff) (a : AdjoinRoot f) :
    (canonicalRepresentative f hf hu a).degree < f.degree ∧
      AdjoinRoot.mk f (canonicalRepresentative f hf hu a) = a := by sorry
end ANTLocal.Ch17
