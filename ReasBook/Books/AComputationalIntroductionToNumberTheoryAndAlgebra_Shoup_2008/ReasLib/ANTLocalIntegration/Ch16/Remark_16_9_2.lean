/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
theorem algebraic_element_quotient_and_basis {F E : Type*} [Field F] [CommRing E]
    [Algebra F E] (a : E) (ha : minpoly F a ≠ 0) :
    (minpoly F a).Monic ∧ (aeval a (minpoly F a)=0) ∧
    (∀ p : F[X], aeval a p=0 ↔ minpoly F a ∣ p) ∧
    (∀ p : F[X], p.Monic → aeval a p=0 →
      p.degree ≤ (minpoly F a).degree → p=minpoly F a) ∧
    (∃ e : AdjoinRoot (minpoly F a) ≃ₐ[F] Algebra.adjoin F {a},
      ∀ p : F[X], ((e (AdjoinRoot.mk (minpoly F a) p) : Algebra.adjoin F {a}) : E)=aeval a p) ∧
    (∃ b : Module.Basis (Fin (minpoly F a).natDegree) F (Algebra.adjoin F {a}),
      ∀ i, ((b i : Algebra.adjoin F {a}) : E)=a^i.val) ∧
    ∀ x : Algebra.adjoin F {a}, ∃! c : Fin (minpoly F a).natDegree → F,
      (x : E)=∑ i, algebraMap F E (c i)*a^i.val := by sorry
end ANTLocal.Ch16
