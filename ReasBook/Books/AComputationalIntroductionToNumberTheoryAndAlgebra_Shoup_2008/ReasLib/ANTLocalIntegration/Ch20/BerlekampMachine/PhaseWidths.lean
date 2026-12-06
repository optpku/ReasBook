/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseB1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

def widthSetup : List NatCommand :=
  [.constant 3 0,.constant 5 1,.add 1 4 4,.add 1 1 9,.constant 11 16384,
   .mul 1 1 11,.constant 11 32,.add 1 1 11,.constant 11 0]

def widthRecord : List NatCommand :=
  [.add 13 11 11,.constant 17 6,.add 13 13 17,.load 17 13,.add 13 1 11,.store 13 17,.add 11 11 5]

def widthLoop (e : ℕ) : Program :=
  [det (.branchNatEq 11 4 (e+9) (e+1))] ++ (controlCode widthRecord ++ [det (.jump e)])
def widthCode (e : ℕ) : Program := controlCode widthSetup ++ widthLoop (e+9)

structure WidthsAt {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (s : State F) (pc k : ℕ) : Prop where
  atPc : s.pc=pc
  live : s.status=.running
  base : s.naturals 1=archivedWidthBase (f.natDegree+1) r
  span : s.naturals 2=(basisFields g).length
  rank : s.naturals 4=r
  one : s.naturals 5=1
  fieldCard : s.naturals 7=Fintype.card F
  width : s.naturals 9=f.natDegree+1
  index : s.naturals 11=k
  origin : s.naturals 15=privateBase (f.natDegree+1)
  source : ∀ i < r, s.naturals (evenCell (i+3))=rowWidth g i
  saved : ∀ i < k, s.naturals (archivedWidthBase (f.natDegree+1) r+i)=rowWidth g i

private theorem recordWidth {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (e k : ℕ) (s : State F) (h : WidthsAt f g s e k) (lt : k<r)
    (loc : Placed P e (widthLoop e)) :
    ∃ z, DetPath P s z 9 ∧ WidthsAt f g z e (k+1) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have cmp : P[e]?=some (det (.branchNatEq 11 4 (e+9) (e+1))) := by
    simpa [widthLoop] using loc 0 (by change 0<9;decide)
  have br := eq_branch_run P s cmp h.atPc h.live
  rw [if_neg (by rw [h.index,h.rank];omega)] at br
  let a := {s with pc:=e+1}
  let b := controlState widthRecord a
  obtain ⟨_,rest⟩ := placed_append loc
  obtain ⟨record,tail⟩ := placed_append rest
  have progress : DetPath P a b 7 := control_run P _ _ _ record rfl h.live
  have pcB : b.pc=e+8 := rfl
  have jmp : P[e+8]?=some (det (.jump e)) := loc 8 (by change 8<9;decide)
  have go := jump_run P b jmp pcB h.live
  let W := f.natDegree+1
  let B := archivedWidthBase W r
  have baseHi : 6+2*r < B := by unfold B archivedWidthBase W; omega
  have far : 18<B := by unfold B archivedWidthBase W; omega
  have Bval : s.naturals 1=B := h.base
  have ii : k+k+6=evenCell (k+3) := by unfold evenCell;omega
  have regs (i : ℕ) (a11 : i≠11) (a13 : i≠13) (a17 : i≠17) (aWrite : i≠B+k) :
      b.naturals i=s.naturals i := by
    simp [b,a,controlState,widthRecord,NatCommand.apply,NatCommand.effect,h.index,Bval,
      Function.update_of_ne,a11,a13,a17,aWrite]
  have wrote : b.naturals (B+k)=rowWidth g k := by
    simp (disch := omega) [b,a,controlState,widthRecord,NatCommand.apply,NatCommand.effect,
      h.index,h.one,Bval,ii,Function.update_of_ne,evenCell,h.source k lt]
  refine ⟨_,br.trans (progress.trans go),?_,rfl,rfl,rfl⟩
  constructor
  · rfl
  · exact h.live
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.base
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.span
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.rank
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.one
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.fieldCard
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.width
  · change b.naturals 11=k+1
    simp (disch := omega) [b,a,controlState,widthRecord,NatCommand.apply,NatCommand.effect,
      h.index,h.one,Bval,Function.update_of_ne]
  · exact (regs _ (by decide) (by decide) (by decide) (by omega)).trans h.origin
  · intro i hi
    exact (regs _ (by unfold evenCell;omega) (by unfold evenCell;omega) (by unfold evenCell;omega)
      (by unfold evenCell;omega)).trans (h.source i hi)
  · intro i hi
    change b.naturals (B+i)=_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact (regs _ (by omega) (by omega) (by omega) (by omega)).trans (h.saved i hi)
    · exact wrote

private theorem width_loop {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (e : ℕ) (loc : Placed P e (widthLoop e)) (left k : ℕ) (total : k+left=r)
    (s : State F) (h : WidthsAt f g s e k) : ∃ ticks z, DetPath P s z ticks ∧
      WidthsAt f g z (e+9) r ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  induction left generalizing k s with
  | zero =>
    simp at total;subst k
    have cmp : P[e]?=some (det (.branchNatEq 11 4 (e+9) (e+1))) := by
      simpa [widthLoop] using loc 0 (by change 0<9;decide)
    have br := eq_branch_run P s cmp h.atPc h.live
    rw [if_pos (h.index.trans h.rank.symm)] at br
    exact ⟨_,_,br,⟨rfl,h.live,h.base,h.span,h.rank,h.one,h.fieldCard,h.width,h.index,
      h.origin,h.source,h.saved⟩,rfl,rfl,rfl⟩
  | succ left ih =>
    obtain ⟨a,one,ready,fs,ops,room⟩ := recordWidth f g P e k s h (by omega) loc
    obtain ⟨ticks,z,rest,done,fs',ops',room'⟩ := ih (k+1) (by omega) a ready
    exact ⟨_,z,one.trans rest,done,fs'.trans fs,ops'.trans ops,room'.trans room⟩

theorem width_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (e : ℕ) (s : State F) (h : SavedBasis f g s e) (loc : Placed P e (widthCode e)) :
    ∃ ticks z, DetPath P s z ticks ∧ WidthsAt f g z (e+18) r ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨setup,loop⟩ := placed_append loc
  let a := controlState widthSetup s
  have start : DetPath P s a 9 := control_run P e _ _ setup h.pc h.live
  have ready : WidthsAt f g a (e+9) 0 := by
    constructor
    · change s.pc+9=e+9;rw [h.pc]
    · exact h.live
    · simp [a,controlState,widthSetup,NatCommand.apply,NatCommand.effect,h.rank,h.degreeWidth,archivedWidthBase]
      omega
    · exact h.span
    · exact h.rank
    · simp [a,controlState,widthSetup,NatCommand.apply,NatCommand.effect]
    · exact h.fieldCard
    · exact h.degreeWidth
    · simp [a,controlState,widthSetup,NatCommand.apply,NatCommand.effect]
    · exact h.archive
    · intro i hi
      simp (disch := omega) [a,controlState,widthSetup,NatCommand.apply,NatCommand.effect,
        evenCell,Function.update_of_ne]
      exact h.widths i hi
    · omega
  obtain ⟨n,z,ran,done,fs,cost,space⟩ := width_loop f g P (e+9) loop r 0 (by omega) a ready
  exact ⟨_,z,start.trans ran,by simpa only [Nat.add_assoc] using done,fs,cost,space⟩

end ANTLocal.Ch20.Berlekamp.Handoff
end
