/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
noncomputable def edfIteration {F : Type*} [Field F] [DecidableEq F]
    (w k : ℕ) (H : Finset F[X]) (draw : F[X] → F[X]) : Finset F[X] := by
  classical
  exact H.biUnion (fun h ↦ let d := monicGCD ((binaryTracePolynomial w k).comp (draw h)) h
    if d=1 ∨ d=h then {h} else {d,h/d})
noncomputable def edfTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (k : ℕ) (draws : ℕ → F[X] → F[X]) : ℕ → Finset F[X]
  | 0 => {f}
  | n+1 => let H := edfTrace f k draws n
           if H.card < f.natDegree/k then edfIteration (Nat.log 2 (Fintype.card F)) k H (draws n)
           else H
def EqualDegreeInput {F : Type*} [Field F] (f : F[X]) (k : ℕ) : Prop :=
  f.Monic ∧ Squarefree f ∧ 0 < f.natDegree ∧ 0 < k ∧
    ∀ g : F[X], Irreducible g → g ∣ f → g.natDegree=k
def EqualDegreeOutput {F : Type*} [Field F] (f : F[X]) (k : ℕ) (out : FieldRAM.Output F) : Prop :=
  ∃ factors : List (F[X] × ℕ), factorizationOutput out factors ∧
    (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
    factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f
theorem edf_trace_invariants {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F[X]) (k : ℕ) (hf : EqualDegreeInput f k) (draws : ℕ → F[X] → F[X]) (n : ℕ) :
    (∏ h ∈ edfTrace f k draws n, h)=f ∧
      (∀ h ∈ edfTrace f k draws n, h.Monic ∧ Squarefree h ∧ 0 < h.natDegree) ∧
      (∀ a ∈ edfTrace f k draws n, ∀ b ∈ edfTrace f k draws n, a ≠ b → IsCoprime a b) ∧
      ((edfTrace f k draws n).card=f.natDegree/k →
        ∀ h ∈ edfTrace f k draws n, Irreducible h ∧ h.natDegree=k) := by sorry
theorem edf_finite_random_program :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem edf_finite_random_program_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k) (C*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20
