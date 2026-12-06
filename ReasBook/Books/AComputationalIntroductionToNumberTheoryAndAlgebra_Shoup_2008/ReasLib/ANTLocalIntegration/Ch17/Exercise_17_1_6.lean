/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch17
noncomputable def zmodCoefficients (p : ℕ) (f : (ZMod p)[X]) : List ℤ :=
  (polynomialCoefficients f).map (fun a ↦ (a.val:ℤ))
noncomputable def compositionTestInput (p : ℕ) (f g h : (ZMod p)[X]) : List ℤ :=
  [(p:ℤ),(f.natDegree+1:ℤ),(g.natDegree+1:ℤ),(h.natDegree+1:ℤ)] ++
    zmodCoefficients p f ++ zmodCoefficients p g ++ zmodCoefficients p h
theorem probabilistic_composition_identity_test :
    ∃ (code : ANTLocal.RandomIntRAM.Program) (C K D : ℕ), 0 < C ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (f g h : (ZMod p)[X]),
        2*g.natDegree*h.natDegree ≤ p →
        ANTLocal.RandomIntRAM.ExpectedWithin code (compositionTestInput p f g h)
          (fun out ↦ out=[0] ∨ out=[1])
          (C*(f.natDegree+g.natDegree+h.natDegree+3)*(Nat.size p)^2) K D ∧
        (f=g.comp h → ANTLocal.RandomIntRAM.ExpectedWithin code (compositionTestInput p f g h)
          (fun out ↦ out=[1])
          (C*(f.natDegree+g.natDegree+h.natDegree+3)*(Nat.size p)^2) K D) ∧
        (f ≠ g.comp h → (999/1000:ℝ≥0∞) ≤
          ANTLocal.RandomIntRAM.outcomeProbability code ANTLocal.RandomIntRAM.noOracles
            (compositionTestInput p f g h) (fun out ↦ out=[0])) := by sorry
end ANTLocal.Ch17
