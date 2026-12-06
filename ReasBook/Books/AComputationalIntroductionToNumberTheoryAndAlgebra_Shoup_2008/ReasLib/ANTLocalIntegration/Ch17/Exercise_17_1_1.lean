/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

noncomputable def residueMultiply {R : Type*} [CommRing R] (f : R[X])
    (hu : IsUnit f.leadingCoeff) (a b : R[X]) : R[X] :=
  (a*b) %ₘ (hu.unit⁻¹ • f)

/-- Least-significant-first square-and-multiply, reducing every product
modulo the monic normalization of f. -/
noncomputable def residuePowerSteps {R : Type*} [CommRing R] (f : R[X])
    (hu : IsUnit f.leadingCoeff) :
    List Bool → R[X] → R[X] → R[X]
  | [], _, acc => acc
  | bit::bits, base, acc =>
    let nextAcc := if bit then residueMultiply f hu acc base else acc
    residuePowerSteps f hu bits (residueMultiply f hu base base) nextAcc

theorem residue_power_algorithm {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (code : Program) (C : ℕ), 0<C ∧ ∀ (f a : R[X]) (hu : IsUnit f.leadingCoeff),
      a.degree < f.degree → ∀ e : ℕ,
      let p := residuePowerSteps f hu e.bits a (1 %ₘ (hu.unit⁻¹ • f))
      p.degree < f.degree ∧ AdjoinRoot.mk f p=(AdjoinRoot.mk f a)^e ∧
      e.bits.length + (e.bits.filter id).length ≤ 2*max 1 e.size ∧
      ∃ out : Output R, polynomialOutput out p ∧
        ComputesWithWorkspace code (polynomialInput [e] [f,a]) out
          (C*(max 1 e.size)*(f.natDegree+1)^2) (C*(f.natDegree+1)) := by sorry

end ANTLocal.Ch17
