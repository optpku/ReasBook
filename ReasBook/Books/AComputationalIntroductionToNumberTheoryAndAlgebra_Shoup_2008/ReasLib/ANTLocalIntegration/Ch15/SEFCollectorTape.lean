/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFConcreteCheckpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRecordRelation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal
open ANTLocal.IntRAM (Memory)
open SEFProduct SEFProposal
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AntStatements.Ch15.SEFParityRows (fillRow)
open SEFFairWord (live)
open Ch3.SignedArithmetic (accurate accurate_seq)
def fixed (pc : ℕ) := pc+404
def write (pc : ℕ) := pc+802
def done (pc : ℕ) := pc+839
def dispatch (pc : ℕ) : IntRAM.Instruction := .branch .lt (.direct 204) (.direct 207) (fixed pc)
def recordCode (pc : ℕ) : RandomIntRAM.Program := (RandomIntRAM.deterministicCode (record.emit (write pc)) ++ [dispatch pc]).map .deterministic
def collector (pc : ℕ) := firstTape pc (write pc) pc ++ (fixedTape (fixed pc) (write pc) (fixed pc) ++ recordCode pc)

private theorem pairTest_length (pc a b : ℕ) : (onePairTape pc a b).length=392 := by
  rw [onePairTape,List.length_append,List.length_append,retry_length];rfl

theorem firstTape_length (pc a b : ℕ) : (firstTape pc a b).length=404 := by
  rw [firstTape,List.length_append,List.length_map,pairTest_length];rfl
theorem fixedTape_length (pc a b : ℕ) : (fixedTape pc a b).length=398 := by
  rw [fixedTape,List.length_append,List.length_map,pairTest_length];rfl
theorem recordLength : accurate record :=
  accurate_seq (accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl)
    (accurate_seq (fun _=>rfl) (fun _=>rfl))))) (accurate_seq (fun _=>rfl) (fun _=>rfl))
theorem collector_length (pc : ℕ) : (collector pc).length=839 := by
  simp only [collector,List.length_append,firstTape_length,fixedTape_length,recordCode,List.length_map];rfl

theorem noOracle (pc : ℕ) : RandomIntRAM.NoOracle (collector pc) := by
  intro key start len out
  simp [collector,firstTape,fixedTape,recordCode,pairCode,bankCode,SEFProposal.setup,SEFFairWord.emit]

private theorem projection {P : RandomIntRAM.Program} {pc : ℕ} {xs : IntRAM.Program}
    (loc : Located P pc (xs.map .deterministic)) : AKS.IntProgram.Placed (RandomIntRAM.deterministicCode P) pc xs := by
  intro i hi
  have actual : P.getD (pc+i) (.deterministic .halt)=.deterministic (xs.getD i .halt) := by
    have hit:=loc i (by simpa using hi)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using hit
  simp only [List.getD_eq_getElem?_getD,RandomIntRAM.deterministicCode,List.getElem?_map] at actual ⊢
  cases h : P[pc+i]? with
  | none => simp [h] at actual ⊢;exact actual
  | some ins => simp only [h,Option.getD_some] at actual;subst ins;simp

structure Installed (P : RandomIntRAM.Program) (pc : ℕ) : Prop where
  first : Located P pc (firstTape pc (write pc) pc)
  next : Located P (fixed pc) (fixedTape (fixed pc) (write pc) (fixed pc))
  record : Occurs (RandomIntRAM.deterministicCode P) (write pc) SEFCollection.record
  branch : (RandomIntRAM.deterministicCode P).getD (write pc+36) .halt=dispatch pc

theorem installed {P : RandomIntRAM.Program} {pc : ℕ} (loc : Located P pc (collector pc)) : Installed P pc := by
  obtain ⟨first,rest⟩:=splitLocated (xs:=firstTape pc (write pc) pc) loc
  rw [firstTape_length] at rest
  obtain ⟨next,last⟩:=splitLocated (xs:=fixedTape (fixed pc) (write pc) (fixed pc)) rest
  rw [fixedTape_length] at last
  change Located P (write pc) (recordCode pc) at last
  obtain ⟨ins,br⟩:=AKS.IntProgram.placed_append (projection last)
  have len : (RandomIntRAM.deterministicCode (record.emit (write pc))).length=36 := recordLength _
  rw [len] at br
  exact ⟨first,next,fun j=>ins j.val (by rw [len];exact j.isLt),br 0 (by simp)⟩

theorem record_dispatch {P : RandomIntRAM.Program} {pc n y w t B a d tm : ℕ} (H : List ℕ) (m : Memory)
    (installed : Installed P pc) (s : Ready n y w t (eAddr t y H.length) B m)
    (ct : Counters t y w H.length m) (old : History t n y w d H m) (fresh : H.length<rowCount y)
    (ar : SEFProposal.AcceptedRow n y a d (eAddr t y H.length) m) (good : acceptPair a d n y)
    (aw : CRT.BitRAM.NaturalWord m (bank w 0) (2*w) a) (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d)
    (fit : a<2^w) (cap : flags t y w+rowCount y ≤ B) :
    ∃ e ≤ 12+8*columns y+6*rowCount y+(7+6*w)+1, ∃ z,
      RandomIntRAM.runSegment P (live (write pc) m tm) e=PMF.pure (live
        (if H.length+1<rowCount y then fixed pc else done pc) z (tm+e)) ∧
      Ready n y w t (eAddr t y (H.length+1)) B z ∧ Counters t y w (H.length+1) z ∧
      History t n y w d (H++[a]) z ∧ CRT.BitRAM.NaturalWord z (bank w 1) (2*w) d ∧
      ∀ i, (212 ≤ i ∧ i<259 ∨ flags t y w ≤ i) → z i=m i := by
  obtain ⟨z,body,ready,count,hist,shift,fr⟩:=record_run (RandomIntRAM.deterministicCode P) (write pc) n y w t B a d H m
    installed.record s ct old fresh ar good aw dw fit cap
  have br:=AKS.IntProgram.branch_path installed.branch (m:=z) (congrArg some count.index) (congrArg some count.count) ready.safe
  have next : (if IntRAM.comparison .lt ((H.length+1:ℕ):ℤ) (rowCount y:ℤ) then fixed pc else write pc+36+1)=
      (if H.length+1<rowCount y then fixed pc else done pc) := by
    simp only [IntRAM.comparison,Int.ofNat_lt,decide_eq_true_eq,done,write]
  rw [next] at br
  obtain ⟨e,te,exec,_⟩:=boundedPath_trans body br
  exact ⟨e,te,z,runSegment_of_projection P _ _ tm e exec,ready,count,hist,shift,fr⟩

end ANTLocal.Ch15.SEFCollection
