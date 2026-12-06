/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open Polynomial
namespace ANTLocal.Computation
/-- Dense coefficient representation; zero has length1, as in the textbook. -/
noncomputable def polynomialCoefficients {R : Type*} [Semiring R] (p : R[X]) : List R :=
  List.ofFn (fun i : Fin (p.natDegree+1) ↦ p.coeff i.val)
noncomputable def polynomialOfList {R : Type*} [Semiring R] (xs : List R) : R[X] :=
  ∑ i ∈ Finset.range xs.length, Polynomial.monomial i (xs[i]?.getD 0)
noncomputable def polynomialInput {R : Type*} [Semiring R]
    (parameters : List ℕ) (polynomials : List R[X]) : FieldRAM.Input R :=
  ⟨parameters ++ polynomials.map (fun p ↦ p.natDegree+1),
    (polynomials.map polynomialCoefficients).flatten⟩
def polynomialOutput {R : Type*} [Semiring R] (out : FieldRAM.Output R) (p : R[X]) : Prop :=
  out.naturals = [] ∧ polynomialOfList out.fields = p
end ANTLocal.Computation
