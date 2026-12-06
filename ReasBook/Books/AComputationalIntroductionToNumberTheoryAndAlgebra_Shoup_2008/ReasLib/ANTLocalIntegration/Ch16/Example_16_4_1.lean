/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Div
@[expose] public section
namespace ANTLocal.Ch16
open Polynomial
theorem quotient_root_generates_and_representatives
    (R : Type*) [CommRing R] [Nontrivial R] (f : R[X])
    (hf : f ≠ 0) (hlc : IsUnit f.leadingCoeff) :
    Algebra.adjoin R ({AdjoinRoot.root f} : Set (AdjoinRoot f)) = ⊤ ∧
      aeval (AdjoinRoot.root f) f = 0 ∧
      ∀ x : AdjoinRoot f, ∃! g : R[X], g.degree < f.degree ∧ AdjoinRoot.mk f g = x := by
  sorry

/-- The continuation of Example 16.11 (PDF pp. 444–445).
Algebra homomorphisms out of the actual quotient send its generator to a root,
evaluate polynomial representatives there, and have the indicated image. -/
theorem quotient_root_homomorphism
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (f : R[X]) (ρ : AdjoinRoot f →ₐ[R] E) :
    aeval (ρ (AdjoinRoot.root f)) f = 0 ∧
      (∀ g : R[X], ρ (AdjoinRoot.mk f g) = aeval (ρ (AdjoinRoot.root f)) g) ∧
      ρ.range = Algebra.adjoin R ({ρ (AdjoinRoot.root f)} : Set E) := by
  sorry

/-- Conversely, evaluation at a root factors uniquely through the same quotient. -/
theorem quotient_root_lift
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (f : R[X]) (ξ' : E) (h : aeval ξ' f = 0) :
    ∃! ρ : AdjoinRoot f →ₐ[R] E,
      ρ (AdjoinRoot.root f) = ξ' ∧ ∀ g : R[X], ρ (AdjoinRoot.mk f g) = aeval ξ' g := by
  sorry

end ANTLocal.Ch16
