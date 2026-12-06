/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_7_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Notation_17_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.ReedSolomon
noncomputable def distance {F : Type*} [Field F] {N : ℕ}
    (x z : Fin N → F) (p : F[X]) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ p.eval (x i) ≠ z i)).card
def Candidate {F : Type*} [Field F] {N : ℕ} (x z : Fin N → F) (m errors : ℕ)
    (p : F[X]) : Prop := p.degree < (m:WithBot ℕ) ∧ distance x z p ≤ errors
noncomputable def decodeViaEEA {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (x z : Fin N → F) (hx : Function.Injective x) (m errors : ℕ) : Option F[X] := by
  classical
  let f := nodeProduct x
  let h := interpolate x z
  let trace := ANTLocal.Ch17.EEA f h (by sorry) (by sorry)
  let selected := trace.find? (fun triple ↦ triple.2.2 ≠ 0 ∧
    triple.1.degree < (m+errors:WithBot ℕ) ∧ triple.2.2.degree ≤ (errors:WithBot ℕ))
  exact match selected with
    | none => none
    | some triple => if triple.2.2 ∣ triple.1 then some (triple.1/triple.2.2) else none
theorem eea_decoder_spec {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (x z : Fin N → F) (hx : Function.Injective x) (m errors : ℕ)
    (hm : 0 < m) (hsize : m+2*errors ≤ N) :
    (∀ p : F[X], Candidate x z m errors p → decodeViaEEA x z hx m errors=some p) ∧
      (decodeViaEEA x z hx m errors=none → ¬ ∃ p : F[X], Candidate x z m errors p) ∧
      ∀ p q : F[X], Candidate x z m errors p → Candidate x z m errors q → p=q := by sorry
theorem eea_decoder_finite_program {F : Type*} [Field F] [DecidableEq F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (N m errors : ℕ) (x z : Fin N → F) (hx : Function.Injective x),
        0 < m → m+2*errors ≤ N → ∃ out : FieldRAM.Output F,
          (match decodeViaEEA x z hx m errors with
            | none => out.naturals=[0] ∧ out.fields=[]
            | some p => out.naturals=[1] ∧ out.fields=polynomialCoefficients p) ∧
          FieldRAM.ComputesWithWorkspace code ⟨[N,m,errors],List.ofFn x ++ List.ofFn z⟩ out
            (C*(N+1)^2) (C*(N+1)^2) := by sorry
end ANTLocal.Ch17.ReedSolomon
