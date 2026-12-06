/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

abbrev strideReg := 200
abbrev commonReg := 201
abbrev cardReg := 202
abbrev poolReg := 203
abbrev totalReg := 204
abbrev doneReg := 205
abbrev sizesReg := 206
abbrev currentWidthReg := 208
abbrev currentAddrReg := 209
abbrev temporaryIndexReg := 210
abbrev widthLimitReg := 211

structure AgendaControls {F : Type*} (s : State F) (W k q done total : ℕ) : Prop where
  stride : s.naturals strideReg=W
  common : s.naturals commonReg=k
  card : s.naturals cardReg=q
  pool : s.naturals poolReg=128*W
  total : s.naturals totalReg=total
  done : s.naturals doneReg=done
  sizes : s.naturals sizesReg=10000
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

def GapZero {F : Type*} [Zero F] (s : State F) (W : ℕ) : Prop :=
  ∀ i, 64*W ≤ i → i < 80*W → s.fields i=0

def bootWrites : List NatCommand :=
  [.constant ctlZero 0, .constant ctlOne 1,
   .copy strideReg 2, .copy commonReg 0, .copy cardReg 1,
   .constant poolReg 128, .mul poolReg poolReg strideReg, .constant totalReg 1,
   .constant doneReg 0, .constant sizesReg 10000, .store sizesReg strideReg,
   .constant moveSrc 0, .copy moveDst poolReg, .copy moveCount strideReg]

def edfBootCode (entry : ℕ) : Program :=
  controlCode bootWrites ++ deterministic (moveCode (entry+14))

theorem edfBootCode_length (entry : ℕ) : (edfBootCode entry).length=20 := rfl

set_option maxHeartbeats 1500000 in
theorem boot_run {F : Type*} [Field F] (P : Program) (f : F[X]) (k q : ℕ)
    (loc : Placed P 0 (edfBootCode 0)) :
    let W := f.natDegree+1
    let inp := polynomialInput [k,q] [f]
    ∃ out, DetPath P (FieldRAM.initial inp) out (15+6*W) ∧ out.pc=20 ∧
      out.status=.running ∧ out.fieldOps=0 ∧ out.fieldSpace≤129*W ∧
      AgendaControls out W k q 0 1 ∧ GapZero out W ∧ out.naturals 10000=W ∧
      ∀ i < W, out.fields (128*W+i)=f.coeff i := by
  let W := f.natDegree+1
  let I := polynomialInput [k,q] [f]
  let start := FieldRAM.initial I
  let prep := controlState bootWrites start
  obtain ⟨cfg,copy⟩ := placed_append loc
  have runCfg : DetPath P start prep 14 := control_run P 0 bootWrites start cfg rfl rfl
  have now : MoveAt prep 14 0 (128*W) W := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        FieldRAM.initial,polynomialInput]
  have regs : AgendaControls prep W k q 0 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        FieldRAM.initial,polynomialInput]
  have width : prep.naturals 10000=W := by
    simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      FieldRAM.initial,polynomialInput]
  have plen : I.fields.length=W := by simp [I,polynomialInput,polynomialCoefficients,W]
  obtain ⟨_,_,prepFields,prepOps,prepSpace⟩ := controlledState_frame bootWrites start
  have val (i : ℕ) (small : i<W) : prep.fields i=f.coeff i := by
    rw [prepFields]
    have h : i < I.fields.length := by simpa [plen] using small
    change I.fields[i]?.getD 0 = f.coeff i
    have coeffs : I.fields=polynomialCoefficients f := by
      simp only [I,polynomialInput,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [coeffs]
    simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos (show i < f.natDegree+1 from small),
      Option.getD_some]
  have unset (i : ℕ) (large : W ≤ i) : prep.fields i=0 := by
    rw [prepFields]
    change I.fields[i]?.getD 0 = 0
    rw [List.getElem?_eq_none (by omega),Option.getD_none]
  have wp : 0 < W := by dsimp [W]; omega
  have apart : 0+W ≤ 128*W ∨ 128*W+W ≤ 0 := .inl (by omega)
  obtain ⟨out,move,ended,keep,ops,space,stored,frame⟩ :=
    move_run P 14 0 (128*W) W prep copy now apart
  have unchanged (i : ℕ) (x : i ≠ moveSrc) (y : i ≠ moveDst) (z : i ≠ moveCount) :=
    keep i x y z
  have controls : AgendaControls out W k q 0 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.stride
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.common
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.card
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.pool
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.total
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.done
    · rw [unchanged _ (by decide) (by decide) (by decide)]; exact regs.sizes
    · exact ended.zero
    · exact ended.one
  have hspace : prep.fieldSpace=W := by rw [prepSpace]; exact plen
  refine ⟨out,?_,ended.pc,ended.running,ops.trans prepOps,?_,controls,?_,?_,?_⟩
  · change DetPath P start out (15+6*W)
    exact (show 14+(6*W+1)=15+6*W by omega) ▸ runCfg.trans move
  · rw [hspace] at space
    omega
  · intro i lo hi
    rw [frame _ (.inl (by omega))]
    exact unset i (by omega)
  · rw [unchanged 10000 (by decide) (by decide) (by decide)]
    exact width
  · intro i hi
    exact (stored i hi).trans (by simpa only [Nat.zero_add] using val i hi)

end ANTLocal.Ch20.EDFMachine
end
