/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_4_EDFCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5

/-! PDF page 552. This estimate precedes the odd-characteristic branch.
The rank identity changes r*k*ell² into ell³. -/
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20

namespace EdFComplexity

theorem edf_rank_of_input {F : Type*} [Field F] (f : F[X]) (k : ℕ)
    (hf : EqualDegreeInput f k) : edfEqualDegreeRank f.natDegree k (f.natDegree/k) := by sorry

/-- The first source bound, on the expected operations of a finite EDF program. -/
theorem edfTotalCost_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*(f.natDegree/k)*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry


/-- Includes the source charge of one field operation per random draw. -/
theorem edfTotalCost_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*(f.natDegree/k)*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry

/-- The same rate expressed in the total degree ell. -/
theorem edfTotalCost_isBigO_cubic :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*f.natDegree^3*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry


/-- Includes the source charge of one field operation per random draw. -/
theorem edfTotalCost_isBigO_cubic_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F = 2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*f.natDegree^3*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry

end EdFComplexity
