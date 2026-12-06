/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_15_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
noncomputable def sourceXPower {R : Type*} [CommRing R] (e : ℤ) : ANTLocal.Ch16.Reversed.Series R :=
  if 0 ≤ e then ANTLocal.Ch16.Reversed.X R ^ e.toNat
  else ANTLocal.Ch16.Reversed.invX R ^ (-e).toNat
theorem reciprocal_floating_approximation {R : Type*} [CommRing R] [Nontrivial R]
    (M : ℕ → ℝ) (hM : ANTLocal.IntRAM.WellBehaved M) (hmul : MultiplicationBound R M) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (h : R[X]) (k : ℕ), h ≠ 0 → IsUnit h.leadingCoeff → 0 < k →
        ∃ (out : FieldRAM.Output R) (g : R[X]) (e : ℤ)
          (inverse error : ANTLocal.Ch16.Reversed.Series R),
          g.natDegree+1=k ∧
          ANTLocal.Ch16.Reversed.polynomialMap R h*inverse=1 ∧
          ANTLocal.Ch16.Reversed.polynomialMap R g*sourceXPower e=(1+error)*inverse ∧
          ANTLocal.Ch16.Reversed.degree error ≤ (Int.neg (Int.ofNat k) : WithBot ℤ) ∧
          out.naturals=[if 0 ≤ e then 0 else 1,e.natAbs] ∧
          out.fields=polynomialCoefficients g ∧
          OperationsWithin code (polynomialInput [k] [h]) out (C*M k) := by sorry
end ANTLocal.Ch17.Fast
