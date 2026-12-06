/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_15_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17
noncomputable def rationalCoefficient {F : Type*} [Field F]
    (s t : F[X]) (n : ℕ) : F :=
  ANTLocal.Ch16.Reversed.coeff
    (ANTLocal.Ch16.Reversed.polynomialMap F s*
      (ANTLocal.Ch16.Reversed.polynomialMap F t)⁻¹) (-((n+1:ℕ):ℤ))
theorem distant_rational_coefficient {F : Type*} [Field F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (s t : F[X]) (k : ℕ), t ≠ 0 → s.degree < t.degree → 0 < k →
        ∃ out : FieldRAM.Output F, out.naturals=[] ∧ out.fields=[rationalCoefficient s t (k-1)] ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [k] [s,t]) out
            (C*Nat.size k*(t.natDegree+1)^2) (C*(t.natDegree+1)^2) := by sorry
end ANTLocal.Ch17
