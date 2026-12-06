/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_4_Iteration
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
open Polynomial

def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

namespace Krylov
variable {F : Type*} [Field F]

/-- The monic polynomial of the given recurrence, without imposing minimality. -/
noncomputable def recurrencePolynomial (E : LinearRecurrence F) : F[X] :=
  X^E.order - ∑ j : Fin E.order, monomial j.val (E.coeffs j)

noncomputable def reducedPowerStep (f : F[X]) (n : ℕ) (state : F[X] × F[X]) (j : ℕ) :
    F[X] × F[X] :=
  ((state.1 * state.1) %ₘ f,
    if n.testBit j then (state.2 * state.1) %ₘ f else state.2)

noncomputable def reducedPower (f : F[X]) (n : ℕ) : F[X] :=
  ((List.range (bitLength n)).foldl (reducedPowerStep f n) (X %ₘ f, 1 %ₘ f)).2

noncomputable def eval (E : LinearRecurrence F) (initial : Fin E.order → F) (n : ℕ) : F :=
  let r := reducedPower (recurrencePolynomial E) n
  ∑ j : Fin E.order, r.coeff j.val * initial j

theorem reducedPower_spec (f : F[X]) (hf : f.Monic) (n : ℕ) :
    reducedPower f n = (X : F[X])^n %ₘ f :=
  sorry

theorem eval_eq_value (E : LinearRecurrence F) (initial : Fin E.order → F) (n : ℕ) :
    eval E initial n = value E initial n :=
  sorry

end Krylov
