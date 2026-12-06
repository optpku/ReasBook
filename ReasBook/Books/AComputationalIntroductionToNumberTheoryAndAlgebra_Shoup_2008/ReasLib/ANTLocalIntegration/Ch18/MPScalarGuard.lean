/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarMachine
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarMachine
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_3_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.BezoutColumn ANTLocal.Ch17.BezoutExchange
open ANTLocal.Ch17.LongRemainder ANTLocal.Ch17.InverseTerminal ANTLocal.Ch17.InverseMachine
namespace ANTLocal.Ch18.MPScalar

/-- All initial and row-exchange returns pass through 78. Register 4 holds
2M+1, so the doubled remainder width is smaller exactly at the threshold.
The user's continuation starts at 80 and reads the second Bézout bank. -/
def thresholdSuffix (tail : Program) : Program :=
  rowsTape 25 78 78 ++ inverseSetupCode 66 78 78 ++
    [.natAdd 31 1 1,.branchNatLt 31 4 80 6] ++ tail

def thresholdProgram (tail : Program) : Program := windowTape 66 (thresholdSuffix tail)

private theorem fetch (tail : Program) :
    (∀ i < 6, (thresholdProgram tail)[i]?=(inversePrefix 66)[i]?) ∧
    (∀ i < 41, (thresholdProgram tail)[25+i]?=(rowsTape 25 78 78)[i]?) ∧
    (∀ i < 12, (thresholdProgram tail)[66+i]?=(inverseSetupCode 66 78 78)[i]?) ∧
    (thresholdProgram tail)[78]?=some (.natAdd 31 1 1) ∧
    (thresholdProgram tail)[79]?=some (.branchNatLt 31 4 80 6) := by
  let A:=rowsTape 25 78 78
  let B:=inverseSetupCode 66 78 78
  let C : Program := [.natAdd 31 1 1,.branchNatLt 31 4 80 6]
  have a : A.length=41 := rfl
  have b : B.length=12 := rfl
  have c : C.length=2 := rfl
  have ab : (A++B).length=53 := by simp only [List.length_append,a,b]
  have abc : (A++B++C).length=55 := by simp only [List.length_append,ab,c]
  have suff : thresholdSuffix tail=A++B++C++tail := rfl
  have fromSuffix (i : ℕ) (hi : i<55) :
      (thresholdProgram tail)[25+i]?=(A++B++C)[i]? := by
    have len : i < (thresholdSuffix tail).length := by rw [suff,List.length_append,abc]; omega
    rw [thresholdProgram,windowTape_suffix 66 _ i len,suff,List.getElem?_append_left (by omega)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    rw [fromSuffix i (by omega),List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · intro i hi
    change (thresholdProgram tail)[66+i]?=B[i]?
    rw [show 66+i=25+(41+i) by omega,fromSuffix (41+i) (by omega),
      List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),a,Nat.add_sub_cancel_left]
  · have h:=fromSuffix 53 (by decide)
    rw [List.getElem?_append_right (by omega),ab] at h
    exact h
  · have h:=fromSuffix 54 (by decide)
    rw [List.getElem?_append_right (by omega),ab] at h
    exact h

theorem thresholdProgram_continuation (tail : Program) (i : ℕ) (hi : i<tail.length) :
    (thresholdProgram tail)[80+i]?=tail[i]? := by
  rw [show 80+i=25+(55+i) by omega,thresholdProgram,windowTape_suffix]
  · change ((rowsTape 25 78 78 ++ inverseSetupCode 66 78 78 ++
      ([.natAdd 31 1 1,.branchNatLt 31 4 80 6] : Program))++tail)[55+i]?=_
    rw [List.getElem?_append_right (by simp [rowsTape_length,inverseSetupCode_length])]
    simp [rowsTape_length,inverseSetupCode_length]
  · simp [thresholdSuffix,rowsTape_length,inverseSetupCode_length]; omega

variable {F : Type*} [Field F]

private theorem pass_guard (tail : Program) (I : Input F) (clock K : ℕ)
    (N cap : ℕ) (a b p q : F[X]) (hn : N=2*K+1)
    : let v := run (thresholdProgram tail) I clock
      v.pc=78 → WindowStart {v with pc:=6} N cap a b p q →
    let y := run (thresholdProgram tail) I (clock+2)
    y.pc=(if width b ≤ K then 80 else 6) ∧ WindowStart {y with pc:=6} N cap a b p q ∧
      y.fieldOps=v.fieldOps := by
  dsimp only
  intro pc w
  let v := run (thresholdProgram tail) I clock
  change v.pc=78 at pc
  have body := fetch tail
  have alive : v.status=.running := w.running
  have vr : v.naturals 1=width b := w.divisorWidth
  have vn : v.naturals 4=N := w.divisorBase
  have htest : width b + width b < N ↔ width b ≤ K := by omega
  have out : run (thresholdProgram tail) I (clock+2) =
      {v with naturals := Function.update v.naturals 31 (width b+width b), pc := if width b ≤ K then 80 else 6} := by
    change step _ (step _ _) = _
    change step _ (step _ v) = _
    simp [step,pc,alive,body.2.2.2.1,body.2.2.2.2,vr,vn,nextNat,Function.update_of_ne,htest]
  rw [out]
  refine ⟨rfl,?_,rfl⟩
  refine ⟨rfl,w.running,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,w.minSpace,w.maxSpace,w.leftFit,w.rightFit,
    w.leftCross,w.rightCross,w.left,w.right,w.pBank,w.qBank⟩
  all_goals simp [Function.update_of_ne] <;>
    first | exact w.active | exact w.divisorWidth | exact w.zero | exact w.one | exact w.divisorBase |
      exact w.ratio | exact w.scratch | exact w.leftBase | exact w.rightBase | exact w.cap

private structure GuardReady (f h : F[X]) (K : ℕ) (s : State F) (rows : Rows F) : Prop where
  pc : s.pc=(if width rows.second.remainder≤K then 80 else 6)
  banks : WindowStart {s with pc := 6} (width f) (width f+1)
    rows.first.remainder rows.second.remainder rows.first.rightCoeff rows.second.rightCoeff
  law : Good f h (width f+1) rows
  reduced : RightReduced (width f) rows

attribute [local irreducible] run
private theorem guard_initial (tail : Program) (K : ℕ) [DecidableEq F] (f h : F[X]) (hf : f ≠ 0) (lt : h.degree < f.degree) (wn : width f=2*K+1) :
    let input := polynomialInput [] [f,h]
    ∃ clock, GuardReady f h K (run (thresholdProgram tail) input clock) (startRows f h) ∧
      (run (thresholdProgram tail) input clock).fieldOps ≤ 1 ∧ inverseRank (startRows f h) ≤ 2*width f := by
  let N := width f
  let input := polynomialInput [] [f,h]
  have less : width h < N := inverse_input_width_lt hf lt
  have initialGood : Good f h (N+1) (startRows f h) := good_start f h N le_rfl less.le
  have initialReduced : RightReduced N (startRows f h) := rightReduced_start less
  obtain ⟨clock,physical⟩ := inverse_start_correct (thresholdProgram tail) f h 66 78 78 hf lt
    (fetch tail).1 (fetch tail).2.2.1
  let s := run (thresholdProgram tail) input clock
  have phys : InverseStart s f h 78 78 := physical
  have initialRows : startRows f h = (⟨⟨f,1,0⟩,⟨h,0,1⟩⟩ : Rows F) := by
    unfold startRows orderRows
    exact if_pos less.le
  have pc : s.pc=78 := by simpa using phys.pc
  have banks : WindowStart {s with pc:=6} N (N+1) f h 0 1 := by
    have first : width (0 : F[X])+width h ≤ N+1 := by rw [width_zero,Nat.zero_add]; omega
    have second : width (1 : F[X])+width f ≤ N+1 := by
      have hw : width (1 : F[X])=1 := by simp [width]
      rw [hw]
      omega
    exact ⟨rfl,phys.live,phys.r0,phys.r1,phys.r2,phys.r3,phys.r4,phys.r5,phys.r6,phys.r12,
      phys.r13,phys.r18,phys.inputPresent,phys.room,le_rfl,less.le,first,second,
      phys.fBank,phys.hBank,phys.zeroBank,phys.unitBank⟩
  obtain ⟨endpc,endbanks,fee⟩ := pass_guard tail input clock K N (N+1) f h 0 1 wn pc banks
  refine ⟨clock+2,⟨?_,?_,initialGood,initialReduced⟩,fee.le.trans phys.ops,?_⟩
  · rw [initialRows]
    exact endpc
  · rw [initialRows]
    exact endbanks
  · rw [initialRows]
    change N+width h ≤ 2*N
    omega


private theorem guard_next (tail : Program) (K : ℕ) (input : Input F) (f h : F[X]) (hf : f ≠ 0)
    (time : ℕ) (z : Rows F) (ready : GuardReady f h K (run (thresholdProgram tail) input time) z)
    (notSmall : K < width z.second.remainder) (wn : width f = 2*K+1) :
    ∃ fuel, GuardReady f h K (run (thresholdProgram tail) input (time+fuel)) (advance z) ∧
      inverseRank (advance z) < inverseRank z ∧
      (run (thresholdProgram tail) input (time+fuel)).fieldOps ≤
        (run (thresholdProgram tail) input time).fieldOps+10*width f := by
  let N := width f
  let M := N+1
  let a := z.first
  let b := z.second
  let updated := updateRow a b
  let before := run (thresholdProgram tail) input time
  have pos : 0 < N := width_pos.mpr hf
  have ordered : width b.remainder ≤ width a.remainder := ready.law.ordered
  have nonzero : z.second.remainder ≠ 0 := width_pos.mp (by omega)
  have entry : before.pc=6 := ready.pc.trans (if_neg (by omega))
  have inBank : WindowStart before N M a.remainder b.remainder a.rightCoeff b.rightCoeff := by
    have hfix : {before with pc:=6}=before := by rw [←entry]
    exact hfix ▸ ready.banks
  have ⟨newLaw,drop⟩ := inverse_rank_drop ready.law nonzero
  have right := rightReduced_advance N z nonzero ready.reduced
    (rightUpdated_cross N z ordered nonzero inBank.leftCross inBank.rightCross)
  obtain ⟨fuel,result,widthDrop,cost⟩ := window_cancel 66 (thresholdSuffix tail) inBank nonzero ordered
  let middle := time+fuel
  let out := run (thresholdProgram tail) input middle
  have clock : out=(step (thresholdProgram tail))^[fuel] before :=
    run_then_iterate_inverse (thresholdProgram tail) input time fuel
  have data : WindowStart out N M updated.remainder b.remainder updated.rightCoeff b.rightCoeff := by
    rw [clock]
    exact result
  have cost' : out.fieldOps ≤ before.fieldOps+(2*N+2*M+3)+(width a.remainder-width updated.remainder) := by
    rw [clock]
    exact cost
  have oneBudget : out.fieldOps ≤ before.fieldOps+10*N := by
    have hA : width a.remainder ≤ N := inBank.leftFit
    have hdiff : width a.remainder-width updated.remainder ≤ N :=
      (Nat.sub_le _ _).trans hA
    change out.fieldOps ≤ before.fieldOps+(2*N+2*(N+1)+3)+(width a.remainder-width updated.remainder) at cost'
    omega
  by_cases keep : width b.remainder ≤ width updated.remainder
  · have next : advance z=(⟨updated,b⟩ : Rows F) := if_pos keep
    have fixPc : {out with pc := 6}=out := by rw [←data.pc]
    have head : out.pc=(if width b.remainder≤K then 80 else 6) :=
      data.pc.trans (if_neg (by change ¬width z.second.remainder≤K; omega)).symm
    have newReady : GuardReady f h K out (advance z) := by
      refine ⟨?_,?_,newLaw,right⟩
      · rw [next]
        exact head
      · rw [next,fixPc]
        exact data
    exact ⟨fuel,newReady,drop,oneBudget⟩
  · have small : width updated.remainder < width b.remainder := Nat.lt_of_not_ge keep
    let swappedAt := middle+1
    let front := run (thresholdProgram tail) input swappedAt
    have stepOut : front={out with pc := 25} := by
      change run (thresholdProgram tail) input (middle+1)={out with pc := 25}
      rw [run]
      exact window_exit_small 66 (thresholdSuffix tail) data small
    have layout : RowsLayout front N M (width updated.remainder) (width b.remainder) := by
      rw [stepOut]
      exact ⟨data.running,data.active,data.divisorWidth,data.zero,data.one,data.divisorBase,
        data.leftBase,data.rightBase,data.cap⟩
    have pc25 : front.pc=25 := by rw [stepOut]
    have exchange := rowsTape_correct (thresholdProgram tail) input swappedAt 25 78 78 N M
      (width updated.remainder) (width b.remainder) (fetch tail).2.1 pc25 layout
    let nextAt := swappedAt+rowsFuel N M
    let y := run (thresholdProgram tail) input nextAt
    have next : advance z=(⟨b,updated⟩ : Rows F) := if_neg keep
    have window : WindowStart {y with pc := 6} N M b.remainder updated.remainder
        b.rightCoeff updated.rightCoeff := by
      let g := exchange.layout
      refine ⟨rfl,g.live,g.leftWidth,g.rightWidth,g.zero,g.one,g.span,exchange.ratio,exchange.scratch,
        g.coeffLeft,g.coeffRight,g.coeffSpan,?_,?_,data.rightFit,data.leftFit,
        data.rightCross,data.leftCross,?_,?_,?_,?_⟩
      · have min : N+width b.remainder ≤ front.fieldSpace := by rw [stepOut]; exact data.minSpace
        have large : front.fieldSpace ≤ y.fieldSpace := by
          have ran : y=(step (thresholdProgram tail))^[rowsFuel N M] front :=
            run_then_iterate_inverse (thresholdProgram tail) input swappedAt (rowsFuel N M)
          rw [ran]
          exact runWindow_fieldSpace_increases 66 (thresholdSuffix tail) (rowsFuel N M) front
        exact ((Nat.add_le_add_left small.le N).trans min).trans large
      · have prev : front.fieldSpace ≤ 2*N+2+2*M := by rw [stepOut]; exact data.maxSpace
        exact exchange.room.trans (max_le prev le_rfl)
      · intro i hi
        have read := exchange.leftRemainder i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        by_cases active : i < width b.remainder
        · exact (read.trans (if_pos active)).trans (data.right i active)
        · exact (read.trans (if_neg active)).trans (coeff_when_past _ _ (by omega)).symm
      · intro i hi
        have read := exchange.rightRemainder i (hi.trans_le data.leftFit)
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.left i (hi.trans_le data.leftFit))
      · intro i hi
        have read := exchange.leftBezout i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.qBank i hi)
      · intro i hi
        have read := exchange.rightBezout i hi
        rw [show front.fields=out.fields by rw [stepOut]] at read
        exact read.trans (data.pBank i hi)
    have pcGate : y.pc=78 := by simpa using exchange.pc
    obtain ⟨endpc,endbank,free⟩ := pass_guard tail input nextAt K N M b.remainder
      updated.remainder b.rightCoeff updated.rightCoeff wn pcGate window
    have nextReady : GuardReady f h K (run (thresholdProgram tail) input (nextAt+2)) (advance z) := by
      refine ⟨?_,?_,newLaw,right⟩
      · rw [next]
        exact endpc
      · rw [next]
        exact endbank
    have pay : y.fieldOps ≤ before.fieldOps+10*N :=
      (exchange.charge.trans (by rw [stepOut] : front.fieldOps=out.fieldOps)).le.trans oneBudget
    have clocked : time+(fuel+1+rowsFuel N M+2)=nextAt+2 := by
      dsimp only [nextAt,swappedAt,middle]
      omega
    exact ⟨fuel+1+rowsFuel N M+2,by rw [clocked]; exact ⟨nextReady,drop,free.le.trans pay⟩⟩

/-- The threshold test is executed by the program. The same run hands the candidate
and its degree bound to the caller's continuation at PC 80. -/
theorem threshold_reaches_continuation (tail : Program) (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0) (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M) :
    let f : F[X] := X^(2*M)
    let h := reversedSamples M z
    let N := 2*M+1
    ∃ (clock : ℕ) (t : F[X]), let v := run (thresholdProgram tail) (polynomialInput [] [f,h]) clock
      v.pc=80 ∧ v.status=.running ∧ v.naturals 1≤M ∧ t.natDegree≤M ∧
      t*C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z ∧
      (v.naturals 2=0 ∧ v.naturals 3=1 ∧ v.naturals 4=N ∧ v.naturals 13=2*N+2+(N+1)) ∧
      (∀ i<N+1, v.fields (2*N+2+(N+1)+i)=t.coeff i) ∧
      v.fieldOps ≤ 1 + (2*N)*(10*N) ∧ v.fieldSpace ≤ 2*N+2+2*(N+1) := by
  classical
  let f : F[X] := X^(2*M)
  let H := reversedSamples M z
  let I := polynomialInput [] [f,H]
  let N := 2*M+1
  have hf : f ≠ 0 := pow_ne_zero _ X_ne_zero
  have hwd : width f=N := width_Xpow M
  have hd : H.degree<f.degree := by
    rw [show f=(X : F[X])^(2*M) by rfl,degree_X_pow]
    exact ofFn_degree_lt _
  have start := guard_initial tail M f H hf hd hwd
  obtain ⟨initial,ready,initCharge,initRank⟩ := start
  have large : M < width (startRows f H).first.remainder := by
    have lt := width_lt_iff.mpr hd
    unfold startRows orderRows
    rw [if_pos lt.le]
    change M < width f
    rw [hwd]
    dsimp [N]; omega
  let result (time : ℕ) (bound : ℕ) := ∃ (clock : ℕ) (t : F[X]),
    let v := run (thresholdProgram tail) I clock
    v.pc=80 ∧ v.status=.running ∧ v.naturals 1≤M ∧ t.natDegree≤M ∧
      t*C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z ∧
      (v.naturals 2=0 ∧ v.naturals 3=1 ∧ v.naturals 4=N ∧ v.naturals 13=2*N+2+(N+1)) ∧
      (∀ i<N+1, v.fields (2*N+2+(N+1)+i)=t.coeff i) ∧
      v.fieldOps ≤ (run (thresholdProgram tail) I time).fieldOps+bound*(10*N) ∧
      v.fieldSpace ≤ 2*N+2+2*(N+1)
  have follow (rank time : ℕ) (w : Rows F) (hr : inverseRank w=rank)
      (hw : GuardReady f H M (run (thresholdProgram tail) I time) w)
      (orientation : oriented w) (hi : M<width w.first.remainder) : result time rank := by
    induction rank using Nat.strong_induction_on generalizing time w with
    | h rank ih =>
      let v := run (thresholdProgram tail) I time
      by_cases done : width w.second.remainder ≤ M
      · let t := w.second.rightCoeff
        have cross : width t + width w.first.remainder ≤ N+1 := by
          rw [←hwd]; exact hw.banks.rightCross
        have td : t.natDegree ≤ M := by
          by_cases tz : t=0
          · simp [tz]
          rw [width_eq tz] at cross
          dsimp [N] at cross; omega
        have normal : t * C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z :=
          primitive_row_recovers_minpoly z hn hb hw.law.second.symm
            (degree_small_of_width done) td (second_primitive orientation)
        refine ⟨time,t,?_,hw.banks.running,?_,td,normal,?_,?_,by omega,?_⟩
        · exact hw.pc.trans (if_pos done)
        · exact hw.banks.divisorWidth.le.trans done
        · rw [←hwd]
          exact ⟨hw.banks.zero,hw.banks.one,hw.banks.divisorBase,hw.banks.rightBase⟩
        · rw [←hwd]
          exact hw.banks.qBank
        · rw [←hwd]
          exact hw.banks.maxSpace
      · obtain ⟨fuel,next,drop,charge⟩ := guard_next tail M I f H hf time w hw (by omega) hwd
        obtain ⟨clock,t,pc,status,width',deg,normal,regs,memory,total,space⟩ :=
          ih (inverseRank (advance w)) (by omega) (time+fuel) (advance w) rfl next
            (preserved_orientation orientation) (first_stays_large (by omega))
        refine ⟨clock,t,pc,status,width',deg,normal,regs,memory,?_,space⟩
        have mult := Nat.mul_le_mul_right (10*N) (show inverseRank (advance w)+1 ≤ rank by omega)
        rw [Nat.add_mul,Nat.one_mul] at mult
        rw [hwd] at charge
        omega
  obtain ⟨last,t,pc,status,width',deg,normal,regs,memory,charge,space⟩ :=
    follow _ initial _ rfl ready (first_orientation f H) large
  refine ⟨last,t,pc,status,width',deg,normal,regs,memory,?_,space⟩
  change (run (thresholdProgram tail) I initial).fieldOps ≤ 1 at initCharge
  rw [hwd] at initRank
  have mult := Nat.mul_le_mul_right (10*N) initRank
  change (run (thresholdProgram tail) I last).fieldOps ≤ 1 + (2*N)*(10*N)
  omega

end ANTLocal.Ch18.MPScalar
