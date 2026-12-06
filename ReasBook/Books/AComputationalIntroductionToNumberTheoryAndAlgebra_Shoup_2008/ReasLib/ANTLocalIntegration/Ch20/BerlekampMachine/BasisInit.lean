/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.HeaderScan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ZeroBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.AgendaBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def archiveBasePorts : List NatCommand :=
  [.constant ctlZero 0,.constant ctlOne 1,.copy basisCountReg 1,.load fieldCardReg 2,
    .constant 319 16384,.div degreeWidthReg 2 319,.add 319 1 1,.sub degreeWidthReg degreeWidthReg 319,
    .constant widthsBaseReg 32,.add widthsBaseReg widthsBaseReg 2,.copy inputSpanReg 4]

def archiveAddressPorts : List NatCommand :=
  [
    .constant basisDataReg 512,.mul basisDataReg basisDataReg degreeWidthReg,.mul basisDataReg basisDataReg degreeWidthReg,
    .constant sampleBaseReg 80,.mul sampleBaseReg sampleBaseReg degreeWidthReg,
    .constant drawBaseReg 82,.mul drawBaseReg drawBaseReg degreeWidthReg,
    .constant scalarTempReg 83,.mul scalarTempReg scalarTempReg degreeWidthReg]

def archiveMovePorts : List NatCommand :=
  [
    .constant moveSrc 0,.copy moveDst basisDataReg,.copy moveCount inputSpanReg]

def archivePorts : List NatCommand := archiveBasePorts ++ archiveAddressPorts ++ archiveMovePorts

def slotZeroPorts : List NatCommand :=
  [.constant moveSrc 0,.constant moveDst 128,.mul moveDst moveDst degreeWidthReg,
    .copy moveCount degreeWidthReg,.constant 320 10000,.store 320 degreeWidthReg]

def gapPorts : List NatCommand :=
  [.constant zeroPtr 64,.mul zeroPtr zeroPtr degreeWidthReg,
    .constant zeroLen 16,.mul zeroLen zeroLen degreeWidthReg]

def basisInitCode : Program :=
  headerSaveCode ++ (headerScanCode 43 ++
    (controlCode archivePorts ++ (deterministic (moveCode 79) ++
      (controlCode slotZeroPorts ++ (deterministic (moveCode 91) ++
        (controlCode gapPorts ++ zeroCode 101))))))

theorem basisInitCode_length : basisInitCode.length=106 := rfl

private theorem init_sites {P : Program} (loc : Placed P 0 basisInitCode) :
    Placed P 0 headerSaveCode ∧ Placed P 43 (headerScanCode 43) ∧
    Placed P 56 (controlCode archivePorts) ∧ Placed P 79 (deterministic (moveCode 79)) ∧
    Placed P 85 (controlCode slotZeroPorts) ∧ Placed P 91 (deterministic (moveCode 91)) ∧
    Placed P 97 (controlCode gapPorts) ∧ Placed P 101 (zeroCode 101) := by
  unfold basisInitCode at loc
  obtain ⟨a,rest⟩ := placed_append loc
  obtain ⟨b,rest⟩ := placed_append rest
  obtain ⟨c,rest⟩ := placed_append rest
  obtain ⟨d,rest⟩ := placed_append rest
  obtain ⟨e,rest⟩ := placed_append rest
  obtain ⟨f,rest⟩ := placed_append rest
  obtain ⟨g,h⟩ := placed_append rest
  exact ⟨a,b,c,d,e,f,g,h⟩

structure ArchiveAt {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X])
    (s : State F) (w q : ℕ) : Prop where
  move : MoveAt s 79 0 (archivedFieldBase w) (rowOffset g w r)
  width : s.naturals degreeWidthReg=w
  fieldCard : s.naturals fieldCardReg=q
  count : s.naturals basisCountReg=r
  widthBase : s.naturals widthsBaseReg=archivedWidthBase w r
  fieldBase : s.naturals basisDataReg=archivedFieldBase w
  span : s.naturals inputSpanReg=rowOffset g w r
  sample : s.naturals sampleBaseReg=sampleBase w
  draw : s.naturals drawBaseReg=drawBase w
  temp : s.naturals scalarTempReg=scalarTemp w
  widths : ∀ i < r, s.naturals (archivedWidthBase w r+i)=rowWidth g i

set_option maxHeartbeats 2200000 in
theorem archive_prepared {F : Type*} [Field F] {r : ℕ}
    (g : Fin r → F[X]) (s : State F) (w q : ℕ) (h : HeaderScanAt g s 56 w q r) (positive : 0 < w) :
    ArchiveAt g (controlState archivePorts s) w q := by
  let start := controlState archiveBasePorts s
  let addr := controlState archiveAddressPorts start
  let t := controlState archiveMovePorts addr
  have total : t=controlState archivePorts s := by
    simp [t,addr,start,archivePorts,controlState,List.foldl_append]
  rw [←total]
  have atBase : 400 < headerAnchor w r := by
    dsimp only [headerAnchor]
    omega
  have divided : headerAnchor w r/16384=w+2*r := by simp [headerAnchor]
  have diff : w+2*r-(r+r)=w := by omega
  have card : start.naturals fieldCardReg=q := by
    simp (disch := omega) [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,
      NatCommand.effect,Function.update_of_ne,ctlZero,ctlOne,basisCountReg,fieldCardReg,degreeWidthReg,
      widthsBaseReg,inputSpanReg,h.anchor,h.card]
  have nzero : start.naturals ctlZero=0 := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect]
  have none : start.naturals ctlOne=1 := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect]
  have nwidth : start.naturals degreeWidthReg=w := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      h.anchor,h.count,divided,diff]
  have ncount : start.naturals basisCountReg=r := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      h.count]
  have nwidthBase : start.naturals widthsBaseReg=archivedWidthBase w r := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      h.anchor,archivedWidthBase,headerAnchor,Nat.add_comm 32]
  have nspan : start.naturals inputSpanReg=rowOffset g w r := by
    simp [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      h.accum]
  have nrow (i : ℕ) (hi : i < r) : start.naturals (archivedWidthBase w r+i)=rowWidth g i := by
    have hb : 400 < archivedWidthBase w r+i := by
      dsimp only [archivedWidthBase,headerAnchor] at *
      omega
    have stay : start.naturals (archivedWidthBase w r+i)=s.naturals (archivedWidthBase w r+i) := by
      simp (disch:=omega) [start,controlState,archiveBasePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        Function.update_of_ne,ctlZero,ctlOne,basisCountReg,fieldCardReg,degreeWidthReg,widthsBaseReg,inputSpanReg]
    exact stay.trans (h.written i hi)
  have aData : addr.naturals basisDataReg=archivedFieldBase w := by
    simp [addr,controlState,archiveAddressPorts,NatCommand.apply,NatCommand.effect,nwidth,archivedFieldBase]
  have aSample : addr.naturals sampleBaseReg=sampleBase w := by
    simp [addr,controlState,archiveAddressPorts,NatCommand.apply,NatCommand.effect,nwidth,sampleBase]
  have aDraw : addr.naturals drawBaseReg=drawBase w := by
    simp [addr,controlState,archiveAddressPorts,NatCommand.apply,NatCommand.effect,nwidth,drawBase]
  have aTemp : addr.naturals scalarTempReg=scalarTemp w := by
    simp [addr,controlState,archiveAddressPorts,NatCommand.apply,NatCommand.effect,nwidth,scalarTemp]
  have aFrame (i : ℕ) (a₁ : i ≠ basisDataReg) (a₂ : i ≠ sampleBaseReg) (a₃ : i ≠ drawBaseReg)
      (a₄ : i ≠ scalarTempReg) : addr.naturals i=start.naturals i := by
    simp [addr,controlState,archiveAddressPorts,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      a₁,a₂,a₃,a₄]
  have tFrame (i : ℕ) (a₁ : i ≠ moveSrc) (a₂ : i ≠ moveDst) (a₃ : i ≠ moveCount) :
      t.naturals i=addr.naturals i := by
    simp [t,controlState,archiveMovePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,a₁,a₂,a₃]
  have untouched (i : ℕ) (hp : i∈([ctlZero,ctlOne,fieldCardReg,basisCountReg,degreeWidthReg,widthsBaseReg,inputSpanReg]:List ℕ) ∨ 400 < i) :
      t.naturals i=start.naturals i := by
    have ne : ∀ k, k∈([moveSrc,moveDst,moveCount,basisDataReg,sampleBaseReg,drawBaseReg,scalarTempReg]:List ℕ) → i ≠ k := by
      intro k hk
      simp only [moveSrc,moveDst,moveCount,basisDataReg,sampleBaseReg,drawBaseReg,scalarTempReg,
        List.mem_cons,List.not_mem_nil,or_false] at hk
      simp only [ctlZero,ctlOne,fieldCardReg,basisCountReg,degreeWidthReg,widthsBaseReg,inputSpanReg,
        List.mem_cons,List.not_mem_nil,or_false] at hp
      omega
    exact (tFrame _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))).trans
      (aFrame _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)))
  have atTime : t.pc=79 := by
    rw [total,(controlledState_frame archivePorts s).1,h.pc]
    rfl
  have zero : t.naturals ctlZero=0 := (untouched _ (.inl (by decide))).trans nzero
  have one : t.naturals ctlOne=1 := (untouched _ (.inl (by decide))).trans none
  have azero : addr.naturals ctlZero=0 :=
    (aFrame _ (by decide) (by decide) (by decide) (by decide)).trans nzero
  have aspan : addr.naturals inputSpanReg=rowOffset g w r :=
    (aFrame _ (by decide) (by decide) (by decide) (by decide)).trans nspan
  have placed : MoveAt t 79 0 (archivedFieldBase w) (rowOffset g w r) := by
    refine ⟨atTime,h.live,?_,?_,?_,zero,one⟩ <;>
      simp [t,controlState,archiveMovePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        azero,aData,aspan]
  refine ⟨placed,(untouched _ (.inl (by decide))).trans nwidth,(untouched _ (.inl (by decide))).trans card,
    (untouched _ (.inl (by decide))).trans ncount,(untouched _ (.inl (by decide))).trans nwidthBase,
    (tFrame _ (by decide) (by decide) (by decide)).trans aData,(untouched _ (.inl (by decide))).trans nspan,
    (tFrame _ (by decide) (by decide) (by decide)).trans aSample,
    (tFrame _ (by decide) (by decide) (by decide)).trans aDraw,
    (tFrame _ (by decide) (by decide) (by decide)).trans aTemp,?_⟩
  intro i hi
  have hbig : 400 < archivedWidthBase w r+i := by
    dsimp only [archivedWidthBase,headerAnchor] at *
    omega
  exact (untouched _ (.inr hbig)).trans (nrow i hi)

set_option maxHeartbeats 2100000 in
theorem slot_zero_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (s : State F) (pc : s.pc=85) (live : s.status=.running)
    (stored : BasisStored f g s)
    (cells : ∀ i < f.natDegree+1, s.fields i=f.coeff i)
    (setup : Placed P 85 (controlCode slotZeroPorts)) (copy : Placed P 91 (deterministic (moveCode 91))) :
    ∃ z, DetPath P s z (6+(6*(f.natDegree+1)+1)) ∧ z.pc=97 ∧ z.status=.running ∧
      BasisStored f g z ∧ FactorSlot z (f.natDegree+1) 0 f ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (129*(f.natDegree+1)) := by
  let w := f.natDegree+1
  let m := controlState slotZeroPorts s
  have wide : 0 < w := by unfold w; omega
  have path : DetPath P s m 6 := control_run P _ _ _ setup pc live
  have atMove : MoveAt m 91 0 (128*w) w := by
    refine ⟨?_,live,?_,?_,?_,?_,?_⟩
    · rw [(controlledState_frame slotZeroPorts s).1,pc]
      rfl
    all_goals simp [m,controlState,slotZeroPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      stored.width,stored.zero,stored.one,w]
  have put : m.naturals 10000=w := by
    simp [m,controlState,slotZeroPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,stored.width,w]
  obtain ⟨z,moved,ended,mem,ops,space,value,frame⟩ := move_run P 91 0 (128*w) w m copy atMove
    (.inl (by omega))
  have spaceGap : 129*w ≤ archivedFieldBase w := by
    have b := Nat.mul_le_mul_left (512*w) wide
    nlinarith only [b]
  have preserve : BasisStored f g z := by
    apply stored.frame
    · intro j restricted
      have src : j ≠ moveSrc ∧ j ≠ moveDst ∧ j ≠ moveCount ∧ j ≠ 320 ∧ j ≠ 10000 := by
        rcases restricted with small|big
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at small
          dsimp only [moveSrc,moveDst,moveCount]
          omega
        · dsimp only [archivedWidthBase,w,moveSrc,moveDst,moveCount] at *
          omega
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := src
      rw [mem j h₁ h₂ h₃]
      simp [m,controlState,slotZeroPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        Function.update_of_ne,h₁,h₂,h₃,h₄,h₅]
    · intro j big
      change archivedFieldBase w ≤ j at big
      exact frame j (.inr (by omega))
  have fact : FactorSlot z w 0 f := by
    refine ⟨?_,le_rfl,?_⟩
    · change z.naturals 10000=w
      rw [mem 10000 (by decide) (by decide) (by decide)]
      exact put
    · intro i hi
      have orig : m.fields (0+i)=f.coeff i := by
        change s.fields (0+i)=f.coeff i
        simpa only [Nat.zero_add] using cells i hi
      simpa [poolAddress] using (value i hi).trans orig
  refine ⟨z,path.trans moved,ended.pc,ended.running,preserve,fact,ops,?_⟩
  exact space.trans (max_le (le_max_left _ _) (max_le ((by omega : 0+w ≤ 129*w).trans
    (le_max_right _ _)) ((by omega : 128*w+w ≤ 129*w).trans (le_max_right _ _))))

set_option maxHeartbeats 2100000 in
theorem clear_gap_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (s : State F) (pc : s.pc=97) (live : s.status=.running)
    (stored : BasisStored f g s) (factor : FactorSlot s (f.natDegree+1) 0 f)
    (config : Placed P 97 (controlCode gapPorts)) (clear : Placed P 101 (zeroCode 101)) :
    ∃ z, DetPath P s z (4+(5*(16*(f.natDegree+1))+1)) ∧ z.pc=106 ∧ z.status=.running ∧
      BasisStored f g z ∧ FactorSlot z (f.natDegree+1) 0 f ∧ GapZero z (f.natDegree+1) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (80*(f.natDegree+1)) := by
  let w := f.natDegree+1
  let m := controlState gapPorts s
  have wpos : 0 < w := by unfold w; omega
  have gapBelow : 80*w ≤ archivedFieldBase w := by
    have b := Nat.mul_le_mul_left (512*w) wpos
    nlinarith only [b]
  have prep : DetPath P s m 4 := control_run P _ _ _ config pc live
  have go : ZeroAt m 101 (64*w) (16*w) := by
    refine ⟨?_,live,?_,?_,?_,?_⟩
    · rw [(controlledState_frame gapPorts s).1,pc]
      rfl
    all_goals simp [m,controlState,gapPorts,NatCommand.apply,NatCommand.effect,stored.width,stored.zero,stored.one,w]
  obtain ⟨z,path,close,keep,ops,space,zero,frame⟩ := zero_run P 101 (64*w) (16*w) m clear go
  have regs (i : ℕ) (a : i ≠ zeroPtr) (b : i ≠ zeroLen) : z.naturals i=s.naturals i := by
    rw [keep _ a b]
    simp [m,controlState,gapPorts,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b]
  have archived : BasisStored f g z := by
    apply stored.frame
    · intro j h
      apply regs
      · rcases h with lo|hi
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
          dsimp only [zeroPtr]
          omega
        · dsimp only [archivedWidthBase,w,zeroPtr] at *
          omega
      · rcases h with lo|hi
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
          dsimp only [zeroLen]
          omega
        · dsimp only [archivedWidthBase,w,zeroLen] at *
          omega
    · intro j high
      change archivedFieldBase w ≤ j at high
      exact frame j (.inr (by omega))
  have keptFactor : FactorSlot z w 0 f := by
    apply factor.frame
    · exact regs 10000 (by decide) (by decide)
    · intro j hi
      apply frame
      right
      change 64*w+16*w ≤ 128*w+0*w+j
      omega
  refine ⟨z,prep.trans path,close.pc,close.live,archived,keptFactor,?_,ops,?_⟩
  · intro i lo hi
    change 64*w ≤ i at lo
    change i < 80*w at hi
    rw [←show 64*w+(i-64*w)=i by omega]
    exact zero _ (by omega)
  · change z.fieldSpace ≤ max s.fieldSpace (80*w)
    change z.fieldSpace ≤ max s.fieldSpace (64*w+16*w) at space
    simpa only [show 64*w+16*w=80*w by omega] using space

set_option maxHeartbeats 2600000 in
theorem basis_init_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (loc : Placed P 0 basisInitCode) (rle : r ≤ f.natDegree)
    (size : ∀ j < r, rowWidth g j ≤ f.natDegree+1) :
    let w := f.natDegree+1
    ∃ z ticks, DetPath P (FieldRAM.initial (b2Input f g)) z ticks ∧ z.pc=106 ∧ z.status=.running ∧
      BasisStored f g z ∧ FactorPool z w [f] ∧ GapZero z w ∧ z.fieldOps=0 ∧
      z.fieldSpace ≤ 513*w^2 := by
  let w := f.natDegree+1
  let q := Fintype.card F
  let input := b2Input f g
  let s := FieldRAM.initial input
  let len := rowOffset g w r
  let bank := archivedFieldBase w
  let cap := 513*w^2
  have wpos : 0 < w := by unfold w; omega
  have count : r < w := Nat.lt_succ_of_le rle
  have lenBound : len ≤ w^2 := span_in_work_bound rle size
  have bankTotal : bank+len ≤ cap := by
    dsimp only [bank,archivedFieldBase,cap]
    nlinarith only [lenBound]
  obtain ⟨save,scan,archPrep,archMove,slotPrep,slotMove,gapPrep,gapMove⟩ := init_sites loc
  obtain ⟨a,first,atA,onA,kept,fA,cA,zA⟩ :=
    header_save_run P w r q s save rfl rfl rfl rfl rfl wpos count
  have begin : HeaderScanAt g a 43 w q 0 := by
    refine ⟨atA,onA,kept.one,kept.count,kept.anchor,kept.index,?_,kept.cutoff,kept.shift,
      kept.card,?_,fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)⟩
    · simpa [rowOffset] using kept.accum
    · intro i hi
      exact (kept.original i hi).trans (initial_width f g i hi)
  obtain ⟨b,scanTicks,scanned,endScan,fB,cB,zB⟩ :=
    scan_headers_run g P 43 w q 0 r a scan begin wpos (by simp)
  let ready := controlState archivePorts b
  have readyPath : DetPath P b ready 23 := control_run P _ _ _ archPrep endScan.pc endScan.live
  have arch := archive_prepared g b w q endScan wpos
  have apart : 0+len ≤ bank := by
    dsimp only [bank,archivedFieldBase]
    nlinarith only [lenBound]
  obtain ⟨m,storedPath,atM,nats,cM,spaceM,data,frame⟩ :=
    move_run P 79 0 bank len ready archMove arch.move (.inl apart)
  have initialField : ready.fields=s.fields := fB.trans fA
  have archived : BasisStored f g m := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,atM.zero,atM.one,?_,?_⟩
    · exact (nats degreeWidthReg (by decide) (by decide) (by decide)).trans arch.width
    · exact (nats fieldCardReg (by decide) (by decide) (by decide)).trans arch.fieldCard
    · exact (nats basisCountReg (by decide) (by decide) (by decide)).trans arch.count
    · exact (nats widthsBaseReg (by decide) (by decide) (by decide)).trans arch.widthBase
    · exact (nats basisDataReg (by decide) (by decide) (by decide)).trans arch.fieldBase
    · exact (nats inputSpanReg (by decide) (by decide) (by decide)).trans arch.span
    · exact (nats sampleBaseReg (by decide) (by decide) (by decide)).trans arch.sample
    · exact (nats drawBaseReg (by decide) (by decide) (by decide)).trans arch.draw
    · exact (nats scalarTempReg (by decide) (by decide) (by decide)).trans arch.temp
    · intro j hj
      apply (nats _ (by dsimp only [archivedWidthBase,moveSrc,w]; omega)
        (by dsimp only [archivedWidthBase,moveDst,w]; omega)
        (by dsimp only [archivedWidthBase,moveCount,w]; omega)).trans
      exact arch.widths j hj
    · intro j i hi
      have jl : j.val+1 ≤ r := j.isLt
      have inside := rowOffset_mono g w jl
      rw [rowOffset_succ] at inside
      have fit : rowOffset g w j+i < len := by dsimp only [len]; omega
      change m.fields (bank+rowOffset g w j+i)=(g j).coeff i
      rw [Nat.add_assoc, data _ fit, Nat.zero_add, initialField]
      exact initial_basis_coeff f g j i hi
  have original (i : ℕ) (hi : i < w) : m.fields i=f.coeff i := by
    have contained : w ≤ len := by simp [len,rowOffset]
    rw [frame i (.inl (by omega)),initialField]
    exact initial_input_coeff f g i hi
  obtain ⟨mid,saveF,midPC,midLive,midBasis,fSlot,midOps,midSpace⟩ :=
    slot_zero_run f g P m atM.pc atM.running archived original slotPrep slotMove
  obtain ⟨z,clear,pc,on,completed,slot,gap,ops,space⟩ :=
    clear_gap_run f g P mid midPC midLive midBasis fSlot gapPrep gapMove
  have out0 : s.fieldOps=0 := rfl
  have cost : z.fieldOps=0 := ops.trans (midOps.trans (cM.trans (cB.trans (cA.trans out0))))
  have mCap : m.fieldSpace ≤ cap := by
    apply spaceM.trans
    change max b.fieldSpace (max (0+len) (bank+len)) ≤ cap
    rw [zB,zA]
    have inputSpace : s.fieldSpace=len := b2Input_span f g
    rw [inputSpace,Nat.zero_add]
    exact max_le ((Nat.le_add_left _ _).trans bankTotal)
      (max_le ((Nat.le_add_left _ _).trans bankTotal) bankTotal)
  have capHi : 129*w ≤ cap := by
    have nh := Nat.mul_le_mul_left (513*w) wpos
    dsimp only [cap]
    nlinarith only [nh]
  have bound : z.fieldSpace ≤ cap := space.trans (max_le
    (midSpace.trans (max_le mCap capHi))
    ((show 80*w ≤ 129*w by omega).trans capHi))
  exact ⟨z,_,first.trans (scanned.trans (readyPath.trans (storedPath.trans (saveF.trans clear)))),
    pc,on,completed,pool_initial_of_slot slot,gap,cost,bound⟩

end ANTLocal.Ch20.Berlekamp.Machine
end
