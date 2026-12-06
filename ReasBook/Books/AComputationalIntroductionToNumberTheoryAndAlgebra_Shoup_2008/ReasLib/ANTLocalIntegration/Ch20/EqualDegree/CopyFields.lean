/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

abbrev outputCursor := 213
abbrev outputDst := 214
abbrev outputSrc := 215
abbrev outputWidth := 216

def outputInit : List NatCommand :=
  [.constant outputCursor 0,.constant outputDst 0,.copy outputSrc poolReg,
   .add outputWidth commonReg ctlOne]

def outputMovePorts : List NatCommand :=
  [.copy moveSrc outputSrc,.copy moveDst outputDst,.copy moveCount outputWidth]

def outputAdvance : List NatCommand :=
  [.add outputCursor outputCursor ctlOne,.add outputDst outputDst outputWidth,
   .add outputSrc outputSrc strideReg]

def outputLoopCode (entry : ℕ) : Program :=
  [det (.branchNatEq outputCursor totalReg (entry+14) (entry+1))] ++
  controlCode outputMovePorts ++ deterministic (moveCode (entry+4)) ++
  controlCode outputAdvance ++ [det (.jump entry)]

def copyFinalCode (entry : ℕ) : Program :=
  controlCode outputInit ++ outputLoopCode (entry+4)

theorem copyFinalCode_length (entry : ℕ) : (copyFinalCode entry).length=18 := rfl

private theorem keep_controls {F : Type*} {s z : State F} {W k q d t : ℕ}
    (old : AgendaControls s W k q d t)
    (keep : ∀ i, i=ctlZero ∨ i=ctlOne ∨ 200 ≤ i ∧ i ≤ 206 → z.naturals i=s.naturals i) :
    AgendaControls z W k q d t := by
  constructor
  · exact (keep _ (by decide)).trans old.stride
  · exact (keep _ (by decide)).trans old.common
  · exact (keep _ (by decide)).trans old.card
  · exact (keep _ (by decide)).trans old.pool
  · exact (keep _ (by decide)).trans old.total
  · exact (keep _ (by decide)).trans old.done
  · exact (keep _ (by decide)).trans old.sizes
  · exact (keep _ (by decide)).trans old.zero
  · exact (keep _ (by decide)).trans old.one

structure CopyOutputAt {F : Type*} [Field F] (s : State F) (pc W k q i : ℕ) (ps : List F[X]) : Prop where
  atPC : s.pc=pc
  live : s.status=.running
  controls : AgendaControls s W k q ps.length ps.length
  cursor : s.naturals outputCursor=i
  dst : s.naturals outputDst=i*(k+1)
  src : s.naturals outputSrc=poolAddress W i
  size : s.naturals outputWidth=k+1
  pool : FactorPool s W ps
  copied : ∀ r (hr : r < i) (idx : r < ps.length) j, j < k+1 → s.fields (r*(k+1)+j)=ps[r].coeff j

private theorem output_prep_frame {F : Type*} (s : State F) (i : ℕ)
    (avoid : i ≠ outputCursor ∧ i ≠ outputDst ∧ i ≠ outputSrc ∧ i ≠ outputWidth) :
    (controlState outputInit s).naturals i=s.naturals i := by
  simp [controlState,outputInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    Function.update_of_ne,avoid.1,avoid.2.1,avoid.2.2.1,avoid.2.2.2]

private theorem output_advance_frame {F : Type*} (s : State F) (i : ℕ)
    (avoid : i ≠ outputCursor ∧ i ≠ outputDst ∧ i ≠ outputSrc) :
    (controlState outputAdvance s).naturals i=s.naturals i := by
  simp [controlState,outputAdvance,NatCommand.apply,NatCommand.effect,
    Function.update_of_ne,avoid.1,avoid.2.1,avoid.2.2]

private theorem output_ports_frame {F : Type*} (s : State F) (i : ℕ)
    (avoid : i ≠ moveSrc ∧ i ≠ moveDst ∧ i ≠ moveCount) :
    (controlState outputMovePorts s).naturals i=s.naturals i := by
  simp [controlState,outputMovePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    Function.update_of_ne,avoid.1,avoid.2.1,avoid.2.2]

set_option maxHeartbeats 1300000 in
private theorem output_step {F : Type*} [Field F] (P : Program) (entry W k q i : ℕ)
    (ps : List F[X]) (s : State F) (loc : Placed P entry (outputLoopCode entry))
    (start : CopyOutputAt s entry W k q i ps) (lt : i < ps.length)
    (degrees : ∀ p ∈ ps, p.natDegree=k) (low : ps.length*(k+1) ≤ 128*W) :
    ∃ z, DetPath P s z (9+6*(k+1)) ∧ CopyOutputAt z entry W k q (i+1) ps ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) := by
  let branch := fun (s : State F) => {s with pc:=entry+1}
  let ready := controlState outputMovePorts (branch s)
  change Placed P entry
    ([det (.branchNatEq outputCursor totalReg (entry+14) (entry+1))] ++
      (controlCode outputMovePorts ++ (deterministic (moveCode (entry+4)) ++
      (controlCode outputAdvance ++ [det (.jump entry)])))) at loc
  obtain ⟨head,rest⟩ := placed_append loc
  obtain ⟨ports,rest⟩ := placed_append rest
  obtain ⟨move,rest⟩ := placed_append rest
  obtain ⟨advance,jump⟩ := placed_append rest
  have bfetch : P[s.pc]?=some (det (.branchNatEq outputCursor totalReg (entry+14) (entry+1))) := by
    simpa [start.atPC] using head 0 (by simp)
  have check : DetPath P s (branch s) 1 :=
    DetPath.one bfetch (by simp [FieldRAM.step,start.live,det_fetch bfetch,branch,start.cursor,
      start.controls.total,lt.ne])
  have ppath : DetPath P (branch s) ready 3 := control_run P (entry+1) _ _ ports rfl start.live
  have rbit : MoveAt ready (entry+4) (poolAddress W i) (i*(k+1)) (k+1) := by
    constructor
    · simp [ready,branch,controlState,outputMovePorts,NatCommand.apply]
    · exact start.live
    · simp [ready,branch,controlState,outputMovePorts,NatCommand.apply,NatCommand.copy,
        NatCommand.effect,start.controls.zero,start.dst,start.src,start.size]
    · simp [ready,branch,controlState,outputMovePorts,NatCommand.apply,NatCommand.copy,
        NatCommand.effect,start.controls.zero,start.dst,start.src,start.size]
    · simp [ready,branch,controlState,outputMovePorts,NatCommand.apply,NatCommand.copy,
        NatCommand.effect,start.controls.zero,start.dst,start.src,start.size]
    · exact (output_ports_frame (branch s) ctlZero (by decide)).trans start.controls.zero
    · exact (output_ports_frame (branch s) ctlOne (by decide)).trans start.controls.one
  have degree : ps[i].natDegree=k := degrees _ (List.getElem_mem lt)
  have slot := start.pool i lt
  have width : k+1 ≤ W := by simpa only [degree] using slot.span
  have destHi : i*(k+1)+(k+1) ≤ 128*W := by
    have a := Nat.mul_le_mul_right (k+1) lt
    rw [Nat.succ_mul] at a
    exact a.trans low
  have apart : poolAddress W i+(k+1) ≤ i*(k+1) ∨ i*(k+1)+(k+1) ≤ poolAddress W i :=
    .inr (destHi.trans (by simp [poolAddress]))
  have moveloc : Placed P (entry+4) (deterministic (moveCode (entry+4))) := by
    simpa only [List.length_singleton,controlCode,List.length_map,List.length_cons,List.length_nil,
      outputMovePorts,Nat.reduceAdd,Nat.add_assoc] using move
  obtain ⟨m,mpath,mAt,mpreserve,mops,mspace,mcopy,mframe⟩ :=
    move_run P (entry+4) _ _ _ ready moveloc rbit apart
  have aloc : Placed P (entry+10) (controlCode outputAdvance) := by
    simpa only [List.length_singleton,controlCode,List.length_map,List.length_cons,List.length_nil,
      outputMovePorts,deterministic,moveCode,Nat.reduceAdd,Nat.add_assoc] using advance
  let tail := controlState outputAdvance m
  obtain ⟨tailPC,tailStatus,tailFields,tailOps,tailSpace⟩ := controlledState_frame outputAdvance m
  have apath : DetPath P m tail 3 := control_run P (entry+10) _ _ aloc (by exact mAt.pc) mAt.running
  have jfetch : P[tail.pc]?=some (det (.jump entry)) := by
    have jpc : tail.pc=entry+13 := by rw [tailPC,mAt.pc]; rfl
    rw [jpc]
    have landed : Placed P (entry+13) [det (.jump entry)] := jump
    simpa using landed 0 (by simp)
  let z := {tail with pc:=entry}
  have tailLive : tail.status=.running := tailStatus.trans mAt.running
  have jpath : DetPath P tail z 1 :=
    DetPath.one jfetch (by simp [FieldRAM.step,tailLive,det_fetch jfetch,z])
  have keep0 (r : ℕ) (h : r ≠ moveSrc ∧ r ≠ moveDst ∧ r ≠ moveCount) : m.naturals r=s.naturals r :=
    (mpreserve r h.1 h.2.1 h.2.2).trans (output_ports_frame (branch s) r h)
  have keep (r : ℕ) (h : r=ctlZero ∨ r=ctlOne ∨ 200 ≤ r ∧ r ≤ 206) : z.naturals r=s.naturals r :=
    (output_advance_frame m r (by rcases h with a|a|a <;> dsimp [ctlZero,ctlOne,outputCursor,outputDst,outputSrc] at * <;> omega)).trans
      (keep0 r (by rcases h with a|a|a <;> dsimp [ctlZero,ctlOne,moveSrc,moveDst,moveCount] at * <;> omega))
  have oldFields : ready.fields=s.fields := rfl
  have intact (t : ℕ) (h : t < i*(k+1) ∨ i*(k+1)+(k+1) ≤ t) : z.fields t=s.fields t := by
    change tail.fields t=s.fields t
    rw [tailFields,mframe t h,oldFields]
  have copied (j : ℕ) (small : j < k+1) : z.fields (i*(k+1)+j)=ps[i].coeff j := by
    change tail.fields _ = _
    rw [tailFields,mcopy j small,oldFields]
    apply slot.coefficients
    simpa only [degree] using small
  refine ⟨z,?_,?_,?_,?_⟩
  · have combined := check.trans (ppath.trans (mpath.trans (apath.trans jpath)))
    convert combined using 1 <;> omega
  · refine ⟨rfl,tailStatus.trans mAt.running,keep_controls start.controls keep,?_,?_,?_,?_,?_,?_⟩
    · simp [z,tail,controlState,outputAdvance,NatCommand.apply,NatCommand.effect,
        keep0 outputCursor (by decide),keep0 ctlOne (by decide),start.cursor,start.controls.one]
    · simp [z,tail,controlState,outputAdvance,NatCommand.apply,NatCommand.effect,
        keep0 outputDst (by decide),keep0 outputWidth (by decide),start.dst,start.size,Nat.succ_mul]
    · simp [z,tail,controlState,outputAdvance,NatCommand.apply,NatCommand.effect,
        keep0 outputSrc (by decide),keep0 strideReg (by decide),start.src,start.controls.stride,Nat.succ_mul,
        poolAddress,Nat.add_assoc]
    · exact (output_advance_frame m outputWidth (by decide)).trans
        ((keep0 outputWidth (by decide)).trans start.size)
    · intro r hr
      refine (start.pool r hr).frame ?_ (fun j _ => intact _ (.inr (destHi.trans ?_)))
      · exact (output_advance_frame m _ (by dsimp [widthAddress,outputCursor,outputDst,outputSrc]; omega)).trans
          (keep0 _ (by dsimp [widthAddress,moveSrc,moveDst,moveCount]; omega))
      · dsimp [poolAddress]; omega
    · intro r hr idx j hj
      by_cases isCur : r=i
      · subst r
        exact copied j hj
      · have prev : r < i := by omega
        have right : r*(k+1)+j < i*(k+1) := by
          have h := Nat.mul_le_mul_right (k+1) prev
          rw [Nat.succ_mul] at h
          omega
        exact (intact _ (.inl right)).trans (start.copied r prev idx j hj)
  · exact tailOps.trans mops
  · change tail.fieldSpace ≤ _
    rw [tailSpace]
    apply mspace.trans
    apply max_le (le_max_left _ _)
    apply max_le
    · exact (poolAddress_space lt width).trans (le_max_right _ _)
    · exact destHi.trans ((Nat.mul_le_mul_right W (by omega : 128 ≤ 128+ps.length)).trans (le_max_right _ _))

private theorem copy_loop_run {F : Type*} [Field F] (P : Program) (entry W k q : ℕ)
    (ps : List F[X]) (loc : Placed P entry (outputLoopCode entry))
    (degrees : ∀ p ∈ ps, p.natDegree=k) (low : ps.length*(k+1) ≤ 128*W)
    (steps i : ℕ) (full : i+steps=ps.length) (s : State F)
    (start : CopyOutputAt s entry W k q i ps) :
    ∃ z, DetPath P s z (1+steps*(9+6*(k+1))) ∧ z.pc=entry+14 ∧ z.status=.running ∧
      AgendaControls z W k q ps.length ps.length ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) ∧
      (∀ r (hr : r < ps.length) j, j < k+1 → z.fields (r*(k+1)+j)=ps[r].coeff j) := by
  induction steps generalizing i s with
  | zero =>
    have reached : i=ps.length := by omega
    let z := {s with pc:=entry+14}
    have found : P[s.pc]?=some (det (.branchNatEq outputCursor totalReg (entry+14) (entry+1))) := by
      simpa [start.atPC,outputLoopCode] using loc 0 (by simp [outputLoopCode])
    have step : DetPath P s z 1 := DetPath.one found (by
      simp [FieldRAM.step,start.live,det_fetch found,z,start.cursor,start.controls.total,reached])
    exact ⟨z,by simpa using step,rfl,start.live,keep_controls start.controls (fun _ _ => rfl),rfl,le_max_left _ _,
      fun r hr j hj => start.copied r (by omega) hr j hj⟩
  | succ steps ih =>
    have lt : i < ps.length := by omega
    obtain ⟨m,tick,next,ops,space⟩ := output_step P entry W k q i ps s loc start lt degrees low
    obtain ⟨z,rest,atEnd,live,controls,zops,zspace,cells⟩ := ih (i+1) (by omega) m next
    refine ⟨z,?_,atEnd,live,controls,zops.trans ops,?_,cells⟩
    · have all := tick.trans rest
      convert all using 1
      rw [Nat.succ_mul]
      ac_rfl
    · exact zspace.trans (max_le space (le_max_right _ _))

/-- Copy the whole finalized pool into the output area, preserving the natural
factor-control registers and charging no field operations for these moves. -/
theorem copy_final_run {F : Type*} [Field F] (P : Program) (entry W k q : ℕ)
    (ps : List F[X]) (s : State F) (loc : Placed P entry (copyFinalCode entry))
    (pc : s.pc=entry) (running : s.status=.running)
    (controls : AgendaControls s W k q ps.length ps.length) (pool : FactorPool s W ps)
    (degrees : ∀ p ∈ ps, p.natDegree=k) (low : ps.length*(k+1) ≤ 128*W) :
    ∃ z, DetPath P s z (5+ps.length*(9+6*(k+1))) ∧ z.pc=entry+18 ∧ z.status=.running ∧
      AgendaControls z W k q ps.length ps.length ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) ∧
      (∀ i (hi : i < ps.length) j, j < k+1 → z.fields (i*(k+1)+j)=ps[i].coeff j) := by
  obtain ⟨init,rest⟩ := placed_append loc
  let m := controlState outputInit s
  have first : DetPath P s m 4 := control_run P _ _ _ init pc running
  obtain ⟨mPC,mstatus,mfields,mops,mspace⟩ := controlledState_frame outputInit s
  have setup : CopyOutputAt m (entry+4) W k q 0 ps := by
    refine ⟨by rw [mPC,pc]; rfl,mstatus.trans running,?_,?_,?_,?_,?_,?_,by omega⟩
    · exact keep_controls controls (fun r h => output_prep_frame s r (by
        rcases h with a|a|a <;> dsimp [ctlZero,ctlOne,outputCursor,outputDst,outputSrc,outputWidth] at * <;> omega))
    · simp [m,controlState,outputInit,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    · simp [m,controlState,outputInit,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    · simp [m,controlState,outputInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        controls.pool,controls.zero,poolAddress]
    · simp [m,controlState,outputInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        controls.common,controls.one]
    · intro i hi
      exact (pool i hi).frame (output_prep_frame s _ (by
        dsimp [widthAddress,outputCursor,outputDst,outputSrc,outputWidth]; omega))
        (fun j _ => congrFun mfields (poolAddress W i+j))
  obtain ⟨z,segment,zpc,zstatus,zctl,zops,zspace,cells⟩ :=
    copy_loop_run P (entry+4) W k q ps rest degrees low ps.length 0 (by omega) m setup
  refine ⟨z,?_,by exact zpc,zstatus,zctl,zops.trans mops,?_,cells⟩
  · have all := first.trans segment
    convert all using 1
    omega
  · rwa [mspace] at zspace

end ANTLocal.Ch20.EDFMachine
end
