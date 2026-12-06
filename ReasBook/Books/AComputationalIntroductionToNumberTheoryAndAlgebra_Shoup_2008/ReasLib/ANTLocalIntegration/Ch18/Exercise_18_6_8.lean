/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_6_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_6_3
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def monicLcm {F : Type*} [Field F] [DecidableEq F] (a b : F[X]) : F[X] :=
  let p := a*b/EuclideanDomain.gcd a b
  p*C p.leadingCoeff⁻¹
theorem vector_order_from_coordinates {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Module F[X] V] [IsScalarTower F F[X] V]
    (d : InvariantFactors F V) (v : V) (g : Fin d.count → F[X])
    (hcoord : ∀ i, d.equiv v i=Ideal.Quotient.mk (Ideal.span ({d.factor i} : Set F[X])) (g i)) :
    Submodule.annihilator (Submodule.span F[X] ({v} : Set V))=
      Ideal.span ({(List.ofFn fun i ↦
        d.factor i/(EuclideanDomain.gcd (g i) (d.factor i)*
          C (EuclideanDomain.gcd (g i) (d.factor i)).leadingCoeff⁻¹)).foldl monicLcm 1} : Set F[X]) := by sorry
/-- Part (b), restored from the printed page. The full-order probability
can also be obtained from the invariant-factor coordinate formula. -/
theorem vector_order_probability_from_invariant_factors {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (ell s : ℕ) (hell : 0 < ell) (t : Module.End F (Fin ell → F)) :
    lambdaPhi (minpoly F t) s ≤ vectorLcmProbability t s :=
  sorry

end ANTLocal.Ch18
