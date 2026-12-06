/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddFactorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Factorization
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
/-- Reusing natural scratch requires only the three documented input words.
The polynomial coefficient array remains canonical. -/
noncomputable def callerInput {F : Type*} [Field F] (k q : ℕ) (f : F[X]) (scratch : List ℕ) : FieldRAM.Input F :=
  ⟨k::q::(f.natDegree+1)::scratch,polynomialCoefficients f⟩
set_option maxHeartbeats 1500000 in
theorem caller_boot {F : Type*} [Field F] (P : Program) (f : F[X]) (k q : ℕ) (scratch : List ℕ)
    (loc : Placed P 0 (edfBootCode 0)) :
    let W := f.natDegree+1
    let inp := callerInput k q f scratch
    ∃ out, DetPath P (FieldRAM.initial inp) out (15+6*W) ∧ out.pc=20 ∧
      out.status=.running ∧ out.fieldOps=0 ∧ out.fieldSpace≤129*W ∧
      AgendaControls out W k q 0 1 ∧ GapZero out W ∧ out.naturals 10000=W ∧
      ∀ i < W, out.fields (128*W+i)=f.coeff i := by
  let W := f.natDegree+1
  let I := callerInput k q f scratch
  let start := FieldRAM.initial I
  let prep := controlState bootWrites start
  obtain ⟨cfg,copy⟩ := placed_append loc
  have runCfg : DetPath P start prep 14 := control_run P 0 bootWrites start cfg rfl rfl
  have now : MoveAt prep 14 0 (128*W) W := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        FieldRAM.initial,callerInput]
  have regs : AgendaControls prep W k q 0 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        FieldRAM.initial,callerInput]
  have width : prep.naturals 10000=W := by
    simp [prep,start,I,W,controlState,bootWrites,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      FieldRAM.initial,callerInput]
  have plen : I.fields.length=W := by simp [I,callerInput,polynomialCoefficients,W]
  obtain ⟨_,_,prepFields,prepOps,prepSpace⟩ := controlledState_frame bootWrites start
  have val (i : ℕ) (small : i<W) : prep.fields i=f.coeff i := by
    rw [prepFields]
    have h : i < I.fields.length := by simpa [plen] using small
    change I.fields[i]?.getD 0 = f.coeff i
    have coeffs : I.fields=polynomialCoefficients f := by
      rfl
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


end ANTLocal.Ch20.CantorZassenhaus
