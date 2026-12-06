/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Span
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
theorem principal_quotient_submodule {F : Type*} [Field F] [DecidableEq F]
    (f g : F[X]) (hf : f ≠ 0) :
    Nonempty ((Submodule.span F[X]
      ({Ideal.Quotient.mk (Ideal.span ({f} : Set F[X])) g} :
        Set (F[X] ⧸ Ideal.span ({f} : Set F[X])))) ≃ₗ[F[X]]
      (F[X] ⧸ Ideal.span ({f / EuclideanDomain.gcd f g} : Set F[X]))) := by sorry
end ANTLocal.Ch18
