/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Exercise_20_5_5
noncomputable def sharedIteration {F : Type*} [Field F] [DecidableEq F]
    (w k : ℕ) (H : Finset F[X]) (a : F[X]) : Finset F[X] :=
  edfIteration w k H (fun _ ↦ a)
noncomputable def sharedTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (k : ℕ) (draws : ℕ → F[X]) : ℕ → Finset F[X] :=
  edfTrace f k (fun n _ ↦ draws n)
theorem shared_polynomial_pairwise_independence {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w k r : ℕ) (hw : 0 < w) (hk : 0 < k) (hq : Fintype.card F=2^w)
    (f : Fin r → F[X]) (hf : ∀ i, (f i).Monic ∧ Irreducible (f i) ∧ (f i).natDegree=k)
    (hd : Function.Injective f) (i j : Fin r) (hij : i ≠ j) (b c : Bool) :
    polynomialProbability F (2*k) (fun a ↦
      (f i ∣ (binaryTracePolynomial w k).comp a ↔ b=true) ∧
      (f j ∣ (binaryTracePolynomial w k).comp a ↔ c=true))=1/4 := by sorry
theorem shared_draw_edf_cost :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem shared_draw_edf_cost_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20.Exercise_20_5_5
