/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_15_1
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16.Reversed
theorem rationalFunction_embedding {F : Type*} [Field F] :
    ∃ e : RatFunc F →ₐ[F] Series F, Function.Injective e ∧
      ∀ p : F[X], e (algebraMap F[X] (RatFunc F) p) = polynomialMap F p := by sorry
end ANTLocal.Ch16.Reversed
