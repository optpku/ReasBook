/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdRadicalPhase
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def closedAt (body : FieldRAM.Program) := productAt body+4*RadicalProduct.productCode.length

def closedRadical (body : FieldRAM.Program) : Program :=
  sfdRadicalPrefix body (closedAt body) ++ [det (.natConst 1 0),det .halt]

private theorem size_radical (body : FieldRAM.Program) (resume : ℕ) :
    (sfdRadicalPrefix body resume).length=closedAt body := by
  simp only [sfdRadicalPrefix,List.length_append,List.length_singleton,bankCode_length]
  change 18+(1+(4*body.length+(51+(1+4*RadicalProduct.productCode.length))))=_
  unfold closedAt productAt headersAt
  omega

/-- A closed standalone subroutine exposes the auxiliary arrays, which are not
part of its public FieldRAM output, to its enclosing deterministic caller. -/
theorem closed_radical_run :
    ∃ body : FieldRAM.Program, ∃ C : ℕ, 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (f : F[X]), f.Monic → 0<f.natDegree →
      ∃ (fuel : ℕ) (s : State F) (bs : List (F[X]×ℕ)),
        squarefreeDecomposition f bs ∧ SavedRadical f bs s (closedAt body) C ∧
        FieldRAM.run (RandomFieldRAM.deterministicCode (closedRadical body))
          (polynomialInput [Fintype.card F] [f]) fuel =
          {s with pc:=s.pc+1,status:=.done,naturals:=Function.update s.naturals 1 0} := by
  obtain ⟨body,C,pos,run⟩ := sfd_radical_prefix
  refine ⟨body,C,pos,?_⟩
  intro F _ _ f hm hp
  let e := closedAt body
  let P := closedRadical body
  let I := polynomialInput [Fintype.card F] [f]
  have prefixLoc : Placed P 0 (sfdRadicalPrefix body e) := by
    intro i hi
    simp only [P,closedRadical,e,Nat.zero_add,List.getElem?_append_left hi]
  obtain ⟨n,s,bs,h,sfd,save⟩ := run P e prefixLoc f hm hp
  have done := RadicalProduct.advance_path I h (t:=0) rfl
  have k0 : P[e]?=some (det (.natConst 1 0)) := by
    simp [P,closedRadical,List.getElem?_append_right,size_radical,e]
  have k1 : P[e+1]?=some (det .halt) := by
    simp [P,closedRadical,List.getElem?_append_right,size_radical,e]
  refine ⟨(0+n)+1+1,s,bs,sfd,save,?_⟩
  change FieldRAM.step (RandomFieldRAM.deterministicCode P)
      (FieldRAM.step (RandomFieldRAM.deterministicCode P)
        (FieldRAM.run (RandomFieldRAM.deterministicCode P) I (0+n)))=_
  rw [done]
  change FieldRAM.step (RandomFieldRAM.deterministicCode P)
    (FieldRAM.step (RandomFieldRAM.deterministicCode P) s)=_
  simp [FieldRAM.step,save.pc,save.live,det_fetch k0,FieldRAM.nextNat,det_fetch k1]
end ANTLocal.Ch20.Berlekamp.Handoff
end
