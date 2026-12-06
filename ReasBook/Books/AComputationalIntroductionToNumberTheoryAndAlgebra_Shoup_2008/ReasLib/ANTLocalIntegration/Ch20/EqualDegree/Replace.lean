/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine

open Polynomial ANTLocal.Computation

abbrev splitDegreeReg := 214
abbrev splitMetaReg := 215

def replaceCompare : List NatCommand := [.sub splitDegreeReg currentWidthReg ctlOne]

def replaceLeftSetup : List NatCommand :=
  [.constant moveSrc 0, .mul moveDst doneReg strideReg, .add moveDst poolReg moveDst,
   .add moveCount 8 ctlOne, .add splitMetaReg sizesReg doneReg, .store splitMetaReg moveCount]

def replaceRightSetup : List NatCommand :=
  [.constant moveSrc 10, .mul moveSrc moveSrc splitDegreeReg, .constant splitMetaReg 2,
   .add moveSrc moveSrc splitMetaReg, .add moveSrc moveSrc 8,
   .mul moveDst totalReg strideReg, .add moveDst poolReg moveDst, .sub moveCount currentWidthReg 8,
   .add splitMetaReg sizesReg totalReg, .store splitMetaReg moveCount,
   .add totalReg totalReg ctlOne]

/-- Reject a trivial GCD without writing the pool. Otherwise overwrite the
current slot with the GCD and append the quotient in the first unused slot. -/
def replaceCode (entry ret : ℕ) : Program :=
  controlCode replaceCompare ++
  ([det (.branchNatEq 8 ctlZero ret (entry+2)), det (.branchNatEq 8 splitDegreeReg ret (entry+3))] ++
  (controlCode replaceLeftSetup ++ (deterministic (moveCode (entry+9)) ++
  (controlCode replaceRightSetup ++ (deterministic (moveCode (entry+26)) ++ [det (.jump ret)])))))

theorem replaceCode_length (entry ret : ℕ) : (replaceCode entry ret).length=33 := rfl

def replaceTicks (d e : ℕ) : ℕ :=
  if e=0 then 2 else if e=d then 3 else 6*d+35

def replaceTodo {F : Type*} [Field F] (p a b : F[X]) (tail : List F[X]) : List F[X] :=
  if 0 < a.natDegree ∧ 0 < b.natDegree then a::(tail++[b]) else p::tail

private abbrev ReplaceFrame (r : ℕ) : Prop :=
  r≠splitDegreeReg ∧ r≠splitMetaReg ∧ r≠moveSrc ∧ r≠moveDst ∧ r≠moveCount

private theorem slot_above {W i : ℕ} : 128*W ≤ poolAddress W i := Nat.le_add_right _ _

private theorem replace_branch {F : Type*} [Field F] (P : Program) (s : State F)
    {entry r t f : ℕ} (fetch : P[entry]?=some (det (.branchNatEq 8 r t f)))
    (pc : s.pc=entry) (run : s.status=.running) :
    DetPath P s {s with pc:=if s.naturals 8=s.naturals r then t else f} 1 := by
  apply DetPath.one (by simpa [pc] using fetch)
  simp [FieldRAM.step,run,pc,det_fetch fetch] <;> split <;> rfl

private theorem replace_return {F : Type*} [Field F] (P : Program) (s : State F)
    {entry ret : ℕ} (fetch : P[entry]?=some (det (.jump ret)))
    (pc : s.pc=entry) (run : s.status=.running) :
    DetPath P s {s with pc:=ret} 1 := by
  apply DetPath.one (by simpa [pc] using fetch)
  simp [FieldRAM.step,run,pc,det_fetch fetch]

private theorem replaceControlsTransport {F : Type*} {s z : State F} {W k q ix n n' : ℕ}
    (h : AgendaControls s W k q ix n)
    (frame : ∀ r, ReplaceFrame r → r<10000 → r≠totalReg → z.naturals r=s.naturals r)
    (total : z.naturals totalReg=n') : AgendaControls z W k q ix n' := by
  refine ⟨?_,?_,?_,?_,total,?_,?_,?_,?_⟩
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.stride
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.common
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.card
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.pool
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.done
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.sizes
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.zero
  · exact (frame _ (by decide) (by decide) (by decide)).trans h.one

private theorem replaceMetadataFrame (i : ℕ) : ReplaceFrame (widthAddress i) := by
  unfold ReplaceFrame
  simp only [widthAddress,splitDegreeReg,splitMetaReg,moveSrc,moveDst,moveCount]
  omega

set_option maxHeartbeats 3000000 in
/-- The replacement and retry code keeps the invariant of the physical pool. -/
theorem replace_run_framed {F : Type*} [Field F] (P : Program) (entry ret W k q w : ℕ)
    (s : State F) (finished tail : List F[X]) (p a b : F[X])
    (loc : Placed P entry (replaceCode entry ret)) (pc : s.pc=entry) (live : s.status=.running)
    (controls : AgendaControls s W k q finished.length (finished++p::tail).length)
    (pool : FactorPool s W (finished++p::tail)) (gap : GapZero s W)
    (width : s.naturals 207=w)
    (curWidth : s.naturals currentWidthReg=p.natDegree+1)
    (leftDegree : s.naturals 8=a.natDegree) (eLeD : a.natDegree≤p.natDegree)
    (degreeRight : b.natDegree=p.natDegree-a.natDegree)
    (coeffA : ∀ j<a.natDegree+1, s.fields j=a.coeff j)
    (coeffB : ∀ j<b.natDegree+1, s.fields (10*p.natDegree+2+(a.natDegree+j))=b.coeff j) :
    ∃ z, DetPath P s z (replaceTicks p.natDegree a.natDegree) ∧
      z.pc=ret ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace ((128+(finished++p::tail).length+1)*W) ∧
      AgendaControls z W k q finished.length (finished++replaceTodo p a b tail).length ∧
      FactorPool z W (finished++replaceTodo p a b tail) ∧ GapZero z W ∧ z.naturals 207=w ∧
      (∀ i, i < 128*W ∨ (128+(finished++p::tail).length+1)*W ≤ i → z.fields i=s.fields i) ∧
      (∀ r, 260 ≤ r → r ≠ widthAddress finished.length → r ≠ widthAddress (finished++p::tail).length →
        z.naturals r=s.naturals r) := by
  let d := p.natDegree
  let e := a.natDegree
  let ix := finished.length
  let total := (finished++p::tail).length
  let old := poolAddress W ix
  let fresh := poolAddress W total
  let leftWidth := e+1
  let rightWidth := d+1-e
  let packed := 10*d+2+e
  have ixSmall : ix<total := by simp [ix,total]
  have oldBase : 128*W≤old := slot_above
  have freshBase : 128*W≤fresh := slot_above
  have spanP : d+1≤W := by
    have slot := pool ix ixSmall
    have getP : (finished++p::tail)[ix]'ixSmall=p := by simp [ix]
    rw [getP] at slot
    exact slot.span
  have spanA : leftWidth≤W := by omega
  have spanB : rightWidth≤W := by omega
  have rightWidthEq : rightWidth=b.natDegree+1 := by omega
  have apartSlots : old+W≤fresh := poolAddress_apart ixSmall
  have capOld : old+leftWidth≤(128+total+1)*W :=
    poolAddress_space (slots:=total+1) (by omega) spanA
  have capFresh : fresh+rightWidth≤(128+total+1)*W :=
    poolAddress_space (slots:=total+1) (by omega) spanB
  have capA : 0+leftWidth≤old := by omega
  have capB : packed+rightWidth≤fresh := by dsimp [packed,rightWidth]; omega
  obtain ⟨compare,rest⟩ := placed_append loc
  obtain ⟨tests,rest⟩ := placed_append rest
  obtain ⟨toLeft,rest⟩ := placed_append rest
  obtain ⟨copyLeft,rest⟩ := placed_append rest
  obtain ⟨toRight,rest⟩ := placed_append rest
  obtain ⟨copyRight,jump⟩ := placed_append rest
  let checked := controlState replaceCompare s
  have checkedPath : DetPath P s checked 1 := control_run P entry _ s compare pc live
  have checkedPC : checked.pc=entry+1 := by simp [checked,controlState,replaceCompare,NatCommand.apply,pc]
  have checkedLive : checked.status=.running := live
  have checkedNat (r : ℕ) (hr : r≠splitDegreeReg) : checked.naturals r=s.naturals r := by
    simp [checked,controlState,replaceCompare,NatCommand.apply,NatCommand.effect,Function.update_of_ne,hr]
  have checkedDegree : checked.naturals splitDegreeReg=d := by
    simp [checked,controlState,replaceCompare,NatCommand.apply,NatCommand.effect,curWidth,controls.one,d]
  have branchZero : P[entry+1]?=some (det (.branchNatEq 8 ctlZero ret (entry+2))) := by
    exact tests 0 (by simp)
  have branchFull : P[entry+2]?=some (det (.branchNatEq 8 splitDegreeReg ret (entry+3))) := by
    exact tests 1 (by simp)
  have back : P[entry+32]?=some (det (.jump ret)) := by
    exact jump 0 (by simp)
  have checkedLeft : checked.naturals 8=e := by
    rw [checkedNat _ (by decide)]; exact leftDegree
  have checkedZero : checked.naturals ctlZero=0 := by
    rw [checkedNat _ (by decide)]; exact controls.zero
  have keepRejected (z : State F) (hn : z.naturals=checked.naturals) (hf : z.fields=s.fields) :
      AgendaControls z W k q ix total ∧ FactorPool z W (finished++p::tail) ∧ GapZero z W ∧
        z.naturals 207=w := by
    have keep (r : ℕ) (hr : r≠splitDegreeReg) : z.naturals r=s.naturals r := by rw [hn,checkedNat _ hr]
    refine ⟨replaceControlsTransport controls (fun _ exclude _ _ => keep _ exclude.1)
      ((keep _ (by decide)).trans controls.total),?_,?_,(keep _ (by decide)).trans width⟩
    · intro i hi
      exact (pool i hi).frame (keep _ (replaceMetadataFrame i).1)
        (fun j _ => congrFun hf (poolAddress W i+j))
    · intro i lo hi
      rw [hf]
      exact gap i lo hi
  by_cases zero : e=0
  · let out : State F := {checked with pc:=ret}
    have shot : DetPath P checked out 1 := by
      simpa only [checkedLeft,checkedZero,zero,if_true] using
        replace_branch P checked branchZero checkedPC checkedLive
    obtain ⟨outControls,outPool,outGap,outWidth⟩ := keepRejected out rfl rfl
    have same : replaceTodo p a b tail = p::tail := by simp [replaceTodo,show a.natDegree=0 from zero]
    have ticks : replaceTicks d e=2 := by simp [replaceTicks,zero]
    rw [same]
    exact ⟨out,ticks.symm ▸ checkedPath.trans shot,rfl,live,rfl,le_max_left _ _,
      outControls,outPool,outGap,outWidth,fun _ _ => rfl,fun r h _ _ => checkedNat r (by
        dsimp only [splitDegreeReg]; omega)⟩
  let middle : State F := {checked with pc:=entry+2}
  have notZero : DetPath P checked middle 1 := by
    simpa only [checkedLeft,checkedZero,zero,if_false] using
      replace_branch P checked branchZero checkedPC checkedLive
  by_cases full : e=d
  · let out : State F := {middle with pc:=ret}
    have shot : DetPath P middle out 1 := by
      have asChecked : middle.naturals=checked.naturals := rfl
      simpa only [asChecked,checkedLeft,checkedDegree,full,if_true] using
        replace_branch P middle branchFull rfl checkedLive
    obtain ⟨outControls,outPool,outGap,outWidth⟩ := keepRejected out rfl rfl
    have rightZero : b.natDegree=0 := by omega
    have same : replaceTodo p a b tail = p::tail := by simp [replaceTodo,rightZero]
    have ticks : replaceTicks d e=3 := by simp [replaceTicks,show d≠0 by omega,full]
    rw [same]
    exact ⟨out,ticks.symm ▸ checkedPath.trans (notZero.trans shot),rfl,live,rfl,le_max_left _ _,
      outControls,outPool,outGap,outWidth,fun _ _ => rfl,fun r h _ _ => checkedNat r (by
        dsimp only [splitDegreeReg]; omega)⟩
  let begin : State F := {middle with pc:=entry+3}
  have notFull : DetPath P middle begin 1 := by
    have asChecked : middle.naturals=checked.naturals := rfl
    simpa only [asChecked,checkedLeft,checkedDegree,full,if_false] using
      replace_branch P middle branchFull rfl checkedLive
  have beginNat (r : ℕ) (h : r≠splitDegreeReg) : begin.naturals r=s.naturals r := checkedNat r h
  have beginControls : AgendaControls begin W k q ix total :=
    replaceControlsTransport controls (fun _ exclude _ _ => beginNat _ exclude.1)
      ((beginNat _ (by decide)).trans controls.total)
  have beginLeft : begin.naturals 8=e := checkedLeft
  let preA := controlState replaceLeftSetup begin
  have pathA : DetPath P begin preA 6 := control_run P _ _ _ toLeft rfl live
  have beginPC : begin.pc=entry+3 := rfl
  have notMetaA (r : ℕ) (hr : r<10000) : r≠10000+ix := by omega
  have shapeA : MoveAt preA (entry+9) 0 old leftWidth := by
    refine ⟨?_,live,?_,?_,?_,?_,?_⟩ <;>
      simp (disch := decide) [preA,controlState,replaceLeftSetup,NatCommand.apply,NatCommand.effect,
        beginPC,beginLeft,beginControls.stride,beginControls.done,beginControls.pool,beginControls.sizes,
        beginControls.one,beginControls.zero,old,leftWidth,widthAddress,poolAddress,Nat.add_assoc,
        Function.update_of_ne]
    all_goals
      first
      | rw [Function.update_of_ne (notMetaA moveSrc (by decide))]
      | rw [Function.update_of_ne (notMetaA moveDst (by decide))]
      | rw [Function.update_of_ne (notMetaA moveCount (by decide))]
      | rw [Function.update_of_ne (notMetaA ctlZero (by decide))]
      | rw [Function.update_of_ne (notMetaA ctlOne (by decide))]
    all_goals
      simp [Function.update_of_ne,moveSrc,moveDst,moveCount,splitMetaReg,ctlZero,ctlOne,
        beginControls.zero,beginControls.one]
  have preAnat (r) (exclude : ReplaceFrame r) :
      preA.naturals r=Function.update s.naturals (widthAddress ix) leftWidth r := by
    have ⟨noD,noM,noS,noT,noN⟩ := exclude
    by_cases eq : r=10000+ix
    · subst r
      simp [preA,controlState,replaceLeftSetup,NatCommand.apply,NatCommand.effect,
        beginControls.sizes,beginControls.done,beginControls.one,beginLeft,leftWidth,widthAddress]
    · simp [preA,controlState,replaceLeftSetup,NatCommand.apply,NatCommand.effect,eq,
        Function.update_of_ne,noM,noS,noT,noN,beginControls.sizes,beginControls.done,
        beginControls.one,beginLeft,beginNat _ noD,leftWidth,widthAddress]
  obtain ⟨aOut,moveA,aAt,aKeep,aOps,aSpace,aData,aFrame⟩ :=
    move_run P (entry+9) 0 old leftWidth preA copyLeft shapeA (.inl capA)
  have afterA (r) (exclude : ReplaceFrame r) :
      aOut.naturals r=Function.update s.naturals (widthAddress ix) leftWidth r := by
    rw [aKeep _ exclude.2.2.1 exclude.2.2.2.1 exclude.2.2.2.2,preAnat _ exclude]
  have aControl : AgendaControls aOut W k q ix total := by
    have keep (r : ℕ) (exclude : ReplaceFrame r) (small : r<10000) :
        aOut.naturals r=s.naturals r := by
      rw [afterA _ exclude,Function.update_of_ne (by dsimp [widthAddress]; omega)]
    exact replaceControlsTransport controls (fun r ex h _ => keep r ex h)
      ((keep _ (by decide) (by decide)).trans controls.total)
  have preservedA (r) (exclude : ReplaceFrame r) (small : r<10000) :
      aOut.naturals r=s.naturals r := by
    rw [afterA _ exclude,Function.update_of_ne (by dsimp [widthAddress]; omega)]
  have aLeft : aOut.naturals 8=e :=
    (preservedA _ (by decide) (by decide)).trans leftDegree
  have aCurrent : aOut.naturals currentWidthReg=d+1 :=
    (preservedA _ (by decide) (by decide)).trans curWidth
  have aDegree : aOut.naturals splitDegreeReg=d := by
    rw [aKeep _ (by decide) (by decide) (by decide)]
    have beginDegree : begin.naturals splitDegreeReg=d := checkedDegree
    simp (disch := decide) [preA,controlState,replaceLeftSetup,NatCommand.apply,NatCommand.effect,
      beginControls.sizes,beginControls.done,Function.update_of_ne,beginDegree]
    rw [Function.update_of_ne (notMetaA splitDegreeReg (by decide))]
    simp [Function.update_of_ne,splitDegreeReg,moveSrc,moveDst,moveCount,splitMetaReg,beginDegree]
  let preB := controlState replaceRightSetup aOut
  have pathB : DetPath P aOut preB 11 := control_run P (entry+15) _ aOut
    toRight
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using aAt.pc) aAt.running
  have notMetaB (r : ℕ) (hr : r<10000) : r≠10000+total := by omega
  have shapeB : MoveAt preB (entry+26) packed fresh rightWidth := by
    refine ⟨?_,aAt.running,?_,?_,?_,?_,?_⟩ <;>

      simp (disch := decide) [preB,controlState,replaceRightSetup,NatCommand.apply,NatCommand.effect,aAt.pc,
        aControl.stride,aControl.total,aControl.pool,aControl.sizes,aControl.one,aControl.zero,
        aDegree,aLeft,aCurrent,packed,fresh,rightWidth,poolAddress,widthAddress,Nat.add_assoc,
        Function.update_of_ne]
    all_goals
      first
      | rw [Function.update_of_ne (notMetaB moveSrc (by decide))]
      | rw [Function.update_of_ne (notMetaB moveDst (by decide))]
      | rw [Function.update_of_ne (notMetaB moveCount (by decide))]
      | rw [Function.update_of_ne (notMetaB ctlZero (by decide))]
      | rw [Function.update_of_ne (notMetaB ctlOne (by decide))]
    all_goals
      simp [Function.update_of_ne,moveSrc,moveDst,moveCount,splitMetaReg,ctlZero,ctlOne,
        aControl.zero,aControl.one]
  have preBnat (r) (exclude : ReplaceFrame r) (noTotal : r≠totalReg) :
      preB.naturals r=Function.update aOut.naturals (widthAddress total) rightWidth r := by
    have ⟨_,noM,noS,noT,noN⟩ := exclude
    by_cases eq : r=10000+total
    · subst r
      simp [preB,controlState,replaceRightSetup,NatCommand.apply,NatCommand.effect,
        Function.update_of_ne,noTotal,aControl.sizes,aControl.total,
        aCurrent,aLeft,rightWidth,widthAddress]
    · simp [preB,controlState,replaceRightSetup,NatCommand.apply,NatCommand.effect,eq,
        Function.update_of_ne,noM,noS,noT,noN,noTotal,aControl.sizes,aControl.total,
        aCurrent,aLeft,rightWidth,widthAddress]
  have preBtotal : preB.naturals totalReg=total+1 := by
    have different : totalReg ≠ 10000+total := by dsimp [totalReg]; omega
    have other : ctlOne ≠ 10000+total := by dsimp [ctlOne]; omega
    simp [preB,controlState,replaceRightSetup,NatCommand.apply,NatCommand.effect,aControl.sizes,
      aControl.total,aControl.one,different,other]
  obtain ⟨bOut,moveB,bAt,bKeep,bOps,bSpace,bData,bFrame⟩ :=
    move_run P (entry+26) packed fresh rightWidth preB copyRight shapeB (.inl capB)
  let z : State F := {bOut with pc:=ret}
  have lastPath : DetPath P bOut z 1 := replace_return P bOut back
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bAt.pc) bAt.running
  have finalNat (r) (exclude : ReplaceFrame r) (noTotal : r≠totalReg) :
      z.naturals r=Function.update (Function.update s.naturals (widthAddress ix) leftWidth)
        (widthAddress total) rightWidth r := by
    change bOut.naturals r=_
    rw [bKeep _ exclude.2.2.1 exclude.2.2.2.1 exclude.2.2.2.2,preBnat _ exclude noTotal]
    by_cases same : r=widthAddress total
    · subst r; simp
    · rw [Function.update_of_ne same,Function.update_of_ne same,afterA _ exclude]
  have finalTotal : z.naturals totalReg=total+1 := by
    change bOut.naturals totalReg=_
    rw [bKeep _ (by decide) (by decide) (by decide),preBtotal]
  have finalSmall (r) (exclude : ReplaceFrame r) (small : r<10000) (no : r≠totalReg) :
      z.naturals r=s.naturals r := by
    rw [finalNat _ exclude no,Function.update_of_ne (by dsimp [widthAddress]; omega),
      Function.update_of_ne (by dsimp [widthAddress]; omega)]
  have finalA : FactorSlot z W ix a := by
    refine ⟨?_,spanA,?_⟩
    · rw [finalNat _ (replaceMetadataFrame ix) (by dsimp [widthAddress,totalReg]; omega),
        Function.update_of_ne (by dsimp [widthAddress]; omega),Function.update_self]
    · intro j hj
      change bOut.fields (old+j)=a.coeff j
      rw [bFrame _ (.inl (by omega))]
      refine (aData j hj).trans ?_
      change s.fields (0+j)=a.coeff j
      simpa using coeffA j hj
  have finalB : FactorSlot z W total b := by
    refine ⟨?_,by simpa [rightWidthEq] using spanB,?_⟩
    · rw [finalNat _ (replaceMetadataFrame total) (by dsimp [widthAddress,totalReg]; omega),
        Function.update_self,rightWidthEq]
    · intro j hj
      change bOut.fields (fresh+j)=b.coeff j
      have small : j<rightWidth := by simpa [rightWidthEq] using hj
      have packedFresh : packed+j<old := by dsimp [packed]; omega
      rw [bData j small]
      change aOut.fields (packed+j)=b.coeff j
      rw [aFrame _ (.inl packedFresh)]
      change s.fields (10*d+2+e+j)=b.coeff j
      simpa only [Nat.add_assoc] using coeffB j hj
  have finalCells (i : ℕ) (hA : i < old ∨ old + leftWidth ≤ i)
      (hB : i < fresh ∨ fresh + rightWidth ≤ i) :
      z.fields i=s.fields i := by
    change bOut.fields i=s.fields i
    rw [bFrame _ hB]
    exact aFrame i hA
  have finalMetadata (j : ℕ) (a : j≠ix) (b : j≠total) :
      z.naturals (widthAddress j)=s.naturals (widthAddress j) := by
    rw [finalNat _ (replaceMetadataFrame j) (by dsimp [widthAddress,totalReg]; omega),
      Function.update_of_ne (by dsimp [widthAddress]; omega),Function.update_of_ne (by dsimp [widthAddress]; omega)]
  have outPool : FactorPool z W (finished++a::(tail++[b])) :=
    pool.split finalA finalB finalMetadata (by
      intro i hA hB
      exact finalCells i hA (by rw [rightWidthEq]; exact hB))
  have outGap : GapZero z W := by
    intro i lo hi
    rw [finalCells _ (.inl (by omega)) (.inl (by omega))]
    exact gap i lo hi
  have outOps : z.fieldOps=s.fieldOps := bOps.trans aOps
  have outSpace : z.fieldSpace≤max s.fieldSpace ((128+total+1)*W) := by
    change bOut.fieldSpace≤_
    refine bSpace.trans (max_le ?_ (max_le ?_ (capFresh.trans (le_max_right _ _))))
    · exact aSpace.trans (max_le (le_max_left _ _) (max_le
        ((capA.trans (Nat.le_trans (Nat.le_add_right _ _) capOld)).trans (le_max_right _ _))
        (capOld.trans (le_max_right _ _))))
    · exact (capB.trans (Nat.le_trans (Nat.le_add_right _ _) capFresh)).trans (le_max_right _ _)
  have outControls : AgendaControls z W k q ix (total+1) :=
    replaceControlsTransport controls finalSmall finalTotal
  have proper : replaceTodo p a b tail = a::(tail++[b]) := by
    simp [replaceTodo,show 0<a.natDegree by omega,show 0<b.natDegree by omega]
  have clock : replaceTicks d e = 1+1+1+6+(6*leftWidth+1)+11+(6*rightWidth+1)+1 := by
    simp [replaceTicks,zero,full]
    omega
  have path := ((((((checkedPath.trans notZero).trans notFull).trans pathA).trans moveA).trans pathB).trans moveB).trans lastPath
  rw [proper]
  refine ⟨z,clock.symm ▸ path,rfl,bAt.running,outOps,outSpace,
    ?_,outPool,outGap,(finalSmall _ (by decide) (by decide) (by decide)).trans width,?_,?_⟩
  · simpa [List.length_append,List.length_cons,total,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using outControls
  · intro i h
    rcases h with lo | hi
    · exact finalCells i (.inl (lt_of_lt_of_le lo oldBase)) (.inl (lt_of_lt_of_le lo freshBase))
    · exact finalCells i (.inr (capOld.trans hi)) (.inr (capFresh.trans hi))
  · intro r hr ha hb
    have safe : ReplaceFrame r := by
      simp only [ReplaceFrame,splitDegreeReg,splitMetaReg,moveSrc,moveDst,moveCount]
      omega
    have nt : r≠totalReg := by dsimp only [totalReg]; omega
    rw [finalNat _ safe nt,Function.update_of_ne hb,Function.update_of_ne ha]

theorem replace_run {F : Type*} [Field F] (P : Program) (entry ret W k q w : ℕ)
    (s : State F) (finished tail : List F[X]) (p a b : F[X])
    (loc : Placed P entry (replaceCode entry ret)) (pc : s.pc=entry) (live : s.status=.running)
    (controls : AgendaControls s W k q finished.length (finished++p::tail).length)
    (pool : FactorPool s W (finished++p::tail)) (gap : GapZero s W)
    (width : s.naturals 207=w)
    (curWidth : s.naturals currentWidthReg=p.natDegree+1)
    (leftDegree : s.naturals 8=a.natDegree) (eLeD : a.natDegree≤p.natDegree)
    (degreeRight : b.natDegree=p.natDegree-a.natDegree)
    (coeffA : ∀ j<a.natDegree+1, s.fields j=a.coeff j)
    (coeffB : ∀ j<b.natDegree+1, s.fields (10*p.natDegree+2+(a.natDegree+j))=b.coeff j) :
    ∃ z, DetPath P s z (replaceTicks p.natDegree a.natDegree) ∧
      z.pc=ret ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace ((128+(finished++p::tail).length+1)*W) ∧
      AgendaControls z W k q finished.length (finished++replaceTodo p a b tail).length ∧
      FactorPool z W (finished++replaceTodo p a b tail) ∧ GapZero z W ∧ z.naturals 207=w := by
  obtain ⟨z, ran, pc, live, cost, space, controls, pool, gap, width, _, _⟩ :=
    replace_run_framed P entry ret W k q w s finished tail p a b loc pc live controls pool gap
      width curWidth leftDegree eLeD degreeRight coeffA coeffB
  exact ⟨z,ran,pc,live,cost,space,controls,pool,gap,width⟩

end ANTLocal.Ch20.EDFMachine
end
