/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OutputCode

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation EDFMachine

structure PackingAt {F : Type*} [Field F] (s : State F) (pc W k q old i : ℕ)
    (ps : List F[X]) : Prop where
  pcEq : s.pc=pc
  live : s.status=.running
  controls : AgendaControls s W k q old ps.length
  cursor : s.naturals packedCursor=i
  dst : s.naturals packedDst=(fieldPrefix ps i).length
  src : s.naturals packedSrc=poolAddress W i
  archive : s.naturals archiveReg=archiveBase ps.length
  archiveAt : s.naturals archiveCursor=archiveBase ps.length+i
  sourceAt : s.naturals widthCursor=widthAddress i
  pool : FactorPool s W ps
  copied : ∀ j (hj : j < (fieldPrefix ps i).length), s.fields j=(fieldPrefix ps i)[j]
  written : ∀ j (_ : j < i) (hj : j < ps.length),
    s.naturals (archiveBase ps.length+j)=ps[j].natDegree+1

theorem keep_output_controls {F : Type*} {s z : State F} {W k q d c : ℕ}
    (h : AgendaControls s W k q d c)
    (preserved : ∀ r, r=ctlZero ∨ r=ctlOne ∨ 200 ≤ r ∧ r ≤ 206 → z.naturals r=s.naturals r) :
    AgendaControls z W k q d c :=
  ⟨(preserved strideReg (by decide)).trans h.stride,(preserved commonReg (by decide)).trans h.common,
    (preserved cardReg (by decide)).trans h.card,(preserved poolReg (by decide)).trans h.pool,
    (preserved totalReg (by decide)).trans h.total,(preserved doneReg (by decide)).trans h.done,
    (preserved sizesReg (by decide)).trans h.sizes,(preserved ctlZero (by decide)).trans h.zero,
    (preserved ctlOne (by decide)).trans h.one⟩

private theorem packPorts_nats {F : Type*} (s : State F)
    (zero : s.naturals ctlZero=0) (archive : 10000 ≤ s.naturals archiveCursor)
    (high : 10000 ≤ s.naturals widthCursor) :
    (controlState packPorts s).naturals =
      Function.update
        (Function.update (Function.update (Function.update s.naturals moveSrc (s.naturals packedSrc))
           moveDst (s.naturals packedDst)) moveCount (s.naturals (s.naturals widthCursor)))
        (s.naturals archiveCursor) (s.naturals (s.naturals widthCursor)) := by
  change 10000 ≤ s.naturals 218 at high
  change 10000 ≤ s.naturals 217 at archive
  simp (disch := omega) [controlState,packPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    zero,moveSrc,moveDst,moveCount,packedDst,packedSrc,widthCursor,archiveCursor,ctlZero]

private theorem packAdvance_frame {F : Type*} (s : State F) (r : ℕ)
    (avoid : r ≠ packedDst ∧ r ≠ packedSrc ∧ r ≠ archiveCursor ∧ r ≠ widthCursor ∧ r ≠ packedCursor) :
    (controlState packAdvance s).naturals r=s.naturals r := by
  simp [controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    Function.update_of_ne,avoid.1,avoid.2.1,avoid.2.2.1,avoid.2.2.2.1,avoid.2.2.2.2]

set_option maxHeartbeats 1700000 in
private theorem pack_once {F : Type*} [Field F] (P : Program) (entry W k q old i : ℕ)
    (ps : List F[X]) (s : State F) (loc : Placed P entry (packLoop entry))
    (start : PackingAt s entry W k q old i ps) (lt : i < ps.length)
    (low : ((ps.map polynomialCoefficients).flatten).length ≤ 128*W) :
    ∃ ticks z, DetPath P s z ticks ∧ PackingAt z entry W k q old (i+1) ps ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) := by
  let width := ps[i].natDegree+1
  let pos := (fieldPrefix ps i).length
  let base := poolAddress W i
  let archive := archiveBase ps.length+i
  let branch : State F := {s with pc:=entry+1}
  let ready := controlState packPorts branch
  simp only [packLoop,List.append_assoc] at loc
  obtain ⟨head,rest⟩ := placed_append loc
  obtain ⟨ports,rest⟩ := placed_append rest
  obtain ⟨copy,rest⟩ := placed_append rest
  obtain ⟨advance,jump⟩ := placed_append rest
  have bfetch : P[s.pc]?=some (det (.branchNatEq packedCursor totalReg (entry+17) (entry+1))) := by
    simpa [start.pcEq] using head 0 (by simp)
  have check : DetPath P s branch 1 :=
    DetPath.one bfetch (by simp [FieldRAM.step,start.live,det_fetch bfetch,branch,start.cursor,
      start.controls.total,lt.ne])
  have ppath : DetPath P branch ready 4 := control_run P (entry+1) _ _ ports rfl start.live
  have slot := start.pool i lt
  have readyNats : ready.naturals =
      Function.update
        (Function.update (Function.update (Function.update s.naturals moveSrc base) moveDst pos) moveCount width)
        archive width := by
    rw [show ready.naturals= (controlState packPorts branch).naturals by rfl,
      packPorts_nats branch start.controls.zero]
    · simp only [branch,start.src,start.dst,start.sourceAt,start.archiveAt,slot.width,base,pos,archive,width]
    · change 10000 ≤ s.naturals archiveCursor
      rw [start.archiveAt,archiveBase]
      omega
    · change 10000 ≤ s.naturals widthCursor
      rw [start.sourceAt,widthAddress]
      omega
  have frames (r : ℕ) (a : r ≠ moveSrc) (b : r ≠ moveDst) (c : r ≠ moveCount) (d : r ≠ archive) :
      ready.naturals r=s.naturals r := by
    simp [readyNats,Function.update_of_ne,a,b,c,d]
  have big : 10000 ≤ archive := by dsimp [archive,archiveBase]; omega
  have rAt : MoveAt ready (entry+5) base pos width := by
    refine ⟨rfl,start.live,?_,?_,?_,?_,?_⟩
    · simp [readyNats,Function.update_of_ne (show moveSrc ≠ archive by change 240 ≠ archive; omega)]
    · simp [readyNats,Function.update_of_ne (show moveDst ≠ archive by change 241 ≠ archive; omega)]
    · simp [readyNats,Function.update_of_ne (show moveCount ≠ archive by change 242 ≠ archive; omega)]
    · exact (frames _ (by decide) (by decide) (by decide) (by change 245 ≠ archive; omega)).trans start.controls.zero
    · exact (frames _ (by decide) (by decide) (by decide) (by change 246 ≠ archive; omega)).trans start.controls.one
  have nextPrefix : fieldPrefix ps (i+1)=fieldPrefix ps i++polynomialCoefficients ps[i] :=
    fieldPrefix_succ ps lt
  have lengthNext : (fieldPrefix ps (i+1)).length=pos+width := by
    rw [nextPrefix,List.length_append]
    simp [pos,width,polynomialCoefficients]
  have destHigh : pos+width ≤ 128*W := by
    rw [←lengthNext]
    exact (fieldPrefix_length ps _).trans low
  have apart : base+width ≤ pos ∨ pos+width ≤ base := .inr (destHigh.trans (by dsimp [base,poolAddress]; omega))
  have loadSite : Placed P (entry+5) (deterministic (moveCode (entry+5))) := copy
  obtain ⟨m,mpath,mAt,keepMove,mops,mspace,mcopy,mframe⟩ :=
    move_run P (entry+5) _ _ _ ready loadSite rAt apart
  let tail := controlState packAdvance m
  have tailSite : Placed P (entry+11) (controlCode packAdvance) := advance
  have apath : DetPath P m tail 5 := control_run P _ _ _ tailSite mAt.pc mAt.running
  obtain ⟨tailPC,tailStatus,tailFields,tailOps,tailSpace⟩ := controlledState_frame packAdvance m
  have jfetch : P[tail.pc]?=some (det (.jump entry)) := by
    have jpc : tail.pc=entry+16 := by rw [tailPC,mAt.pc]; rfl
    rw [jpc]
    have jloc : Placed P (entry+16) [det (.jump entry)] := jump
    simpa using jloc 0 (by simp)
  let z := {tail with pc:=entry}
  have alive : tail.status=.running := tailStatus.trans mAt.running
  have jpath : DetPath P tail z 1 :=
    DetPath.one jfetch (by simp [FieldRAM.step,alive,det_fetch jfetch,z])
  have keepM (r : ℕ) (a : r ≠ moveSrc) (b : r ≠ moveDst) (c : r ≠ moveCount) (d : r ≠ archive) :
      m.naturals r=s.naturals r :=
    (keepMove _ a b c).trans (frames _ a b c d)
  have preserved (r : ℕ) (h : r < 213 ∨ 218 < r)
      (a : r ≠ moveSrc) (b : r ≠ moveDst) (c : r ≠ moveCount) (d : r ≠ archive) :
      z.naturals r=s.naturals r :=
    (packAdvance_frame m r (by dsimp [packedDst,packedSrc,archiveCursor,widthCursor,packedCursor]; omega)).trans
      (keepM r a b c d)
  have oldFields : ready.fields=s.fields := rfl
  have intact (t : ℕ) (h : t < pos ∨ pos+width ≤ t) : z.fields t=s.fields t := by
    change tail.fields t=s.fields t
    rw [tailFields,mframe t h,oldFields]
  have copied (j : ℕ) (small : j < width) : z.fields (pos+j)=ps[i].coeff j := by
    change tail.fields _ = _
    rw [tailFields,mcopy j small,oldFields]
    exact slot.coefficients j small
  refine ⟨_,z,check.trans (ppath.trans (mpath.trans (apath.trans jpath))),?_,tailOps.trans mops,?_⟩
  refine ⟨rfl,alive,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply keep_output_controls start.controls
    intro r h
    apply preserved r <;> (dsimp only [ctlZero,ctlOne,moveSrc,moveDst,moveCount] at *; omega)
  · have hcur := keepM packedCursor (by decide) (by decide) (by decide) (by change 213 ≠ archive;omega)
    have hone := keepM ctlOne (by decide) (by decide) (by decide) (by change 246 ≠ archive;omega)
    simp [z,tail,controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,hcur,hone,
      start.cursor,start.controls.one]
  · have hzero := keepM ctlZero (by decide) (by decide) (by decide) (by change 245 ≠ archive;omega)
    simp [z,tail,controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,mAt.dst,
      hzero,start.controls.zero,lengthNext]
  · have hsrc := keepM packedSrc (by decide) (by decide) (by decide) (by change 215 ≠ archive;omega)
    have hstride := keepM strideReg (by decide) (by decide) (by decide) (by change 200 ≠ archive;omega)
    simp [z,tail,controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,hsrc,hstride,
      start.src,start.controls.stride,poolAddress,Nat.succ_mul,Nat.add_assoc]
  · exact (packAdvance_frame m archiveReg (by decide)).trans
      ((keepM archiveReg (by decide) (by decide) (by decide) (by change 216 ≠ archive;omega)).trans start.archive)
  · have hat := keepM archiveCursor (by decide) (by decide) (by decide) (by change 217 ≠ archive;omega)
    have hone := keepM ctlOne (by decide) (by decide) (by decide) (by change 246 ≠ archive;omega)
    simp [z,tail,controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,hat,hone,
      start.archiveAt,start.controls.one,Nat.add_assoc]
  · have hat := keepM widthCursor (by decide) (by decide) (by decide) (by change 218 ≠ archive;omega)
    have hone := keepM ctlOne (by decide) (by decide) (by decide) (by change 246 ≠ archive;omega)
    simp [z,tail,controlState,packAdvance,NatCommand.apply,NatCommand.copy,NatCommand.effect,hat,hone,
      start.sourceAt,start.controls.one,widthAddress,Nat.add_assoc]
  · intro r hr
    have natHigh : 10000 ≤ widthAddress r := by dsimp [widthAddress]; omega
    have apart : widthAddress r ≠ archive := by dsimp [widthAddress,archive,archiveBase]; omega
    exact (start.pool r hr).frame (preserved _ (by omega) (by change widthAddress r ≠ 240;omega)
      (by change widthAddress r ≠ 241;omega) (by change widthAddress r ≠ 242;omega) apart)
      (fun j _ => intact _ (.inr (destHigh.trans (by dsimp [poolAddress]; omega))))
  · intro j hj
    have hj' : j < (fieldPrefix ps i ++ polynomialCoefficients ps[i]).length := by simpa only [nextPrefix] using hj
    by_cases oldCell : j < pos
    · rw [show (fieldPrefix ps (i+1))[j] = (fieldPrefix ps i)[j] from
          (getElem_congr_coll nextPrefix).trans (List.getElem_append_left oldCell)]
      exact (intact _ (.inl oldCell)).trans (start.copied _ oldCell)
    · have hPos : pos ≤ j := by omega
      have hWidth : j-pos < width := by
        rw [List.length_append,show (polynomialCoefficients ps[i]).length=width by simp [width,polynomialCoefficients]] at hj'
        omega
      have here : z.fields j=ps[i].coeff (j-pos) := by
        simpa only [Nat.add_sub_of_le hPos] using copied (j-pos) hWidth
      rw [here]
      have cell : (fieldPrefix ps (i+1))[j]=(polynomialCoefficients ps[i])[j-pos]'(by simpa [width,polynomialCoefficients] using hWidth) :=
        (getElem_congr_coll nextPrefix).trans (List.getElem_append_right hPos)
      rw [cell]
      simp only [polynomialCoefficients,List.getElem_ofFn]
  · intro j jlt hj
    have ja : 10000 ≤ archiveBase ps.length+j := by dsimp [archiveBase]; omega
    by_cases e : j=i
    · subst j
      have readyVal : ready.naturals archive=width := by rw [readyNats,Function.update_self]
      change tail.naturals archive=width
      rw [packAdvance_frame _ _ (by dsimp [packedDst,packedSrc,archiveCursor,widthCursor,packedCursor];omega),
        keepMove _ (by change archive ≠ 240;omega) (by change archive ≠ 241;omega) (by change archive ≠ 242;omega)]
      exact readyVal
    · have neq : archiveBase ps.length+j ≠ archive := by dsimp [archive];omega
      rw [preserved _ (by omega) (by change archiveBase ps.length+j ≠ 240;omega)
        (by change archiveBase ps.length+j ≠ 241;omega) (by change archiveBase ps.length+j ≠ 242;omega) neq]
      exact start.written j (by omega) hj
  · change tail.fieldSpace ≤ _
    rw [tailSpace]
    apply mspace.trans
    apply max_le (le_max_left _ _)
    apply max_le
    · exact (poolAddress_space lt slot.span).trans (le_max_right _ _)
    · exact destHigh.trans ((Nat.mul_le_mul_right W (by omega : 128 ≤ 128+ps.length)).trans (le_max_right _ _))


private theorem runPackingLoop {F : Type*} [Field F] (P : Program) (entry W k q old : ℕ)
    (ps : List F[X]) (loc : Placed P entry (packLoop entry))
    (low : ((ps.map polynomialCoefficients).flatten).length ≤ 128*W)
    (remaining i : ℕ) (exactCount : i+remaining=ps.length) (s : State F)
    (start : PackingAt s entry W k q old i ps) :
    ∃ t z, DetPath P s z t ∧ PackingAt z (entry+17) W k q old ps.length ps ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) := by
  induction remaining generalizing i s with
  | zero =>
    have idx : i=ps.length := by omega
    subst i
    let z : State F := {s with pc:=entry+17}
    have fetch : P[s.pc]?=some (det (.branchNatEq packedCursor totalReg (entry+17) (entry+1))) := by
      simpa [start.pcEq,packLoop] using loc 0 (by simp [packLoop])
    have step : DetPath P s z 1 := DetPath.one fetch (by
      simp [FieldRAM.step,start.live,det_fetch fetch,z,start.cursor,start.controls.total])
    have next : PackingAt z (entry+17) W k q old ps.length ps := by
      refine ⟨rfl,start.live,keep_output_controls start.controls (fun _ _ => rfl),start.cursor,start.dst,
        start.src,start.archive,start.archiveAt,start.sourceAt,?_,start.copied,start.written⟩
      intro r hr
      exact (start.pool r hr).frame (z:=z) rfl (fun _ _ => rfl)
    exact ⟨1,z,step,next,rfl,le_max_left _ _⟩
  | succ n ih =>
    obtain ⟨t,m,ran,next,cost,space⟩ :=
      pack_once P entry W k q old i ps s loc start (by omega) low
    obtain ⟨u,z,rest,packed,ops,full⟩ := ih (i+1) (by omega) m next
    exact ⟨t+u,z,ran.trans rest,packed,ops.trans cost,full.trans (max_le space (le_max_right _ _))⟩

private theorem packInit_frame {F : Type*} (s : State F) (r : ℕ)
    (h : r < 213 ∨ 218 < r) :
    (controlState packInit s).naturals r=s.naturals r := by
  simp (disch:=omega) [controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    packedCursor,packedDst,packedSrc,archiveReg,archiveCursor,widthCursor]

theorem pack_run {F : Type*} [Field F] (P : Program) (entry W k q old : ℕ)
    (ps : List F[X]) (s : State F) (loc : Placed P entry (controlCode packInit ++ packLoop (entry+8)))
    (pc : s.pc=entry) (running : s.status=.running)
    (controls : AgendaControls s W k q old ps.length) (pool : FactorPool s W ps)
    (low : ((ps.map polynomialCoefficients).flatten).length ≤ 128*W) :
    ∃ t z, DetPath P s z t ∧ PackingAt z (entry+25) W k q old ps.length ps ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*W) := by
  obtain ⟨prep,loop⟩ := placed_append loc
  let m := controlState packInit s
  have start : DetPath P s m 8 := control_run P _ _ _ prep pc running
  obtain ⟨atPC,alive,fields,ops,space⟩ := controlledState_frame packInit s
  have config : PackingAt m (entry+8) W k q old 0 ps := by
    refine ⟨by rw [atPC,pc];rfl,alive.trans running,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
    · apply keep_output_controls controls
      intro r h
      apply packInit_frame
      rcases h with x|x|x <;> (try dsimp only [ctlZero,ctlOne] at x) <;> omega
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,fieldPrefix]
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,controls.pool,
        controls.zero,poolAddress]
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,controls.total,
        archiveBase,Nat.two_mul,Nat.add_assoc]
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,controls.total,
        controls.zero,archiveBase,Nat.two_mul,Nat.add_assoc]
    · simp [m,controlState,packInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,widthAddress]
    · intro i hi
      exact (pool i hi).frame (packInit_frame _ _ (.inr (by dsimp [widthAddress];omega)))
        (fun j _ => congrFun fields (poolAddress W i+j))
    · intro j hj
      simp [fieldPrefix] at hj
  obtain ⟨t,z,path,out,cost,used⟩ :=
    runPackingLoop P (entry+8) W k q old ps loop low ps.length 0 (by omega) m config
  change m.fieldSpace=s.fieldSpace at space
  exact ⟨8+t,z,start.trans path,out,cost.trans ops,by simpa only [space] using used⟩

end ANTLocal.Ch20.Berlekamp.B2Machine
end
