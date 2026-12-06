/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisSum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ZeroBank

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch19

def samplePorts : List NatCommand :=
  [.copy 61 drawBaseReg,.add 60 61 basisCountReg,.constant 62 0]

def zeroSamplePorts : List NatCommand :=
  [.copy zeroPtr sampleBaseReg,.copy zeroLen degreeWidthReg]

def sumPorts : List NatCommand :=
  [.constant rowIndex 0,.add rowDataPtr basisDataReg degreeWidthReg,.copy drawPtr drawBaseReg]

def sumBodyCode (entry : ℕ) : Program :=
  controlCode zeroSamplePorts ++ (zeroCode (entry+2) ++
    (controlCode sumPorts ++ sumLoopCode (entry+10)))

def basisSampleCode (entry : ℕ) : Program :=
  controlCode samplePorts ++ (drawWindowCode (entry+3) (entry+9) ++ sumBodyCode (entry+9))

theorem sumBodyCode_length (entry : ℕ) : (sumBodyCode entry).length=27 := rfl
theorem basisSampleCode_length (entry : ℕ) : (basisSampleCode entry).length=36 := rfl

noncomputable def sumBodyTicks {F : Type*} [Field F] {r : ℕ} (f : F[X]) (g : Fin r → F[X]) :=
  let w := f.natDegree+1
  2+((5*w+1)+(3+(11*r+7*(rowOffset g w r-w)+1)))

noncomputable def basisSampleTicks {F : Type*} [Field F] {r : ℕ} (f : F[X]) (g : Fin r → F[X]) :=
  3+(4*r+3)+sumBodyTicks f g

def sampleRegisterFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, (i < 60 ∨ 64 < i) → (i < zeroPtr ∨ rowRemaining < i) →
    z.naturals i=s.naturals i

structure BasisSampled {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (s z : State F) (entry : ℕ) : Prop where
  pc : z.pc=entry+36
  live : z.status=.running
  stored : BasisStored f g z
  sample : ∀ j < f.natDegree+1, z.fields (sampleBase (f.natDegree+1)+j)=(samplePolynomial g c).coeff j
  cost : z.fieldOps=s.fieldOps+2*(rowOffset g (f.natDegree+1) r-(f.natDegree+1))
  space : z.fieldSpace ≤ max s.fieldSpace (archivedFieldBase (f.natDegree+1)+rowOffset g (f.natDegree+1) r)
  sampleInSpace : 0 < r → sampleBase (f.natDegree+1)+(f.natDegree+1) ≤ z.fieldSpace
  registers : sampleRegisterFrame s z
  frame : ∀ i, (i < sampleBase (f.natDegree+1) ∨ sampleBase (f.natDegree+1)+(f.natDegree+1) ≤ i) →
    (i < drawBase (f.natDegree+1) ∨ drawBase (f.natDegree+1)+r ≤ i) →
    i ≠ scalarTemp (f.natDegree+1) → z.fields i=s.fields i

private theorem store_frame_of_sample {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {f : F[X]} {g : Fin r → F[X]} {s z : State F}
    (kept : BasisStored f g s) (nats : sampleRegisterFrame s z)
    (fields : ∀ i, archivedFieldBase (f.natDegree+1) ≤ i → z.fields i=s.fields i) :
    BasisStored f g z := by
  apply kept.frame _ fields
  intro i h
  rcases h with small|big
  · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
      sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at small
    apply nats
    · omega
    · dsimp only [zeroPtr,rowRemaining]
      omega
  · apply nats
    · right
      dsimp only [archivedWidthBase] at big
      omega
    · right
      dsimp only [rowRemaining,archivedWidthBase] at *
      omega

set_option maxHeartbeats 2800000 in
theorem sum_body_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (P : Program) (entry : ℕ) (s : State F)
    (loc : Placed P entry (sumBodyCode entry)) (pc : s.pc=entry) (live : s.status=.running)
    (stored : BasisStored f g s)
    (sampled : ∀ j : Fin r, s.fields (drawBase (f.natDegree+1)+j)=c j)
    (rle : r ≤ f.natDegree+1) (size : ∀ j < r, rowWidth g j ≤ f.natDegree+1) :
    let w := f.natDegree+1
    ∃ z, DetPath P s z (sumBodyTicks f g) ∧ SumAt f g c z (entry+27) r ∧
      sampleRegisterFrame s z ∧ sumFieldFrame w s z ∧
      z.fieldOps=s.fieldOps+2*(rowOffset g w r-w) ∧
      z.fieldSpace ≤ max s.fieldSpace (archivedFieldBase w+rowOffset g w r) := by
  let w := f.natDegree+1
  have pos : 0 < w := by unfold w; omega
  have order := bank_order w pos
  unfold sumBodyCode at loc
  obtain ⟨a,tail⟩ := placed_append loc
  obtain ⟨b,tail⟩ := placed_append tail
  obtain ⟨d,tail⟩ := placed_append tail
  have locB : Placed P (entry+2) (zeroCode (entry+2)) := b
  have locD : Placed P (entry+7) (controlCode sumPorts) := d
  have locTail : Placed P (entry+10) (sumLoopCode (entry+10)) := tail
  let first := controlState zeroSamplePorts s
  have step₁ : DetPath P s first 2 := control_run P _ _ _ a pc live
  have begin : ZeroAt first (entry+2) (sampleBase w) w := by
    refine ⟨?_,live,?_,?_,?_,?_⟩ <;>
      simp [first,controlState,zeroSamplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        stored.zero,stored.one,stored.width,stored.sample,pc,w,add_assoc]
  obtain ⟨mid,step₂,ended,keep,ops,extent,zeros,other⟩ :=
    zero_run P (entry+2) (sampleBase w) w first locB begin
  let ready := controlState sumPorts mid
  have step₃ : DetPath P mid ready 3 := control_run P _ _ _ locD ended.pc ended.live
  have controls : sampleRegisterFrame s ready := by
    intro i _ outside
    dsimp only [zeroPtr,rowRemaining] at outside
    have f₁ : i ≠ zeroPtr := by dsimp only [zeroPtr]; omega
    have f₂ : i ≠ zeroLen := by dsimp only [zeroLen]; omega
    have nat : ready.naturals i=mid.naturals i := by
      have outside₁ : i ≠ rowIndex := by dsimp only [rowIndex]; omega
      have outside₂ : i ≠ rowDataPtr := by dsimp only [rowDataPtr]; omega
      have outside₃ : i ≠ drawPtr := by dsimp only [drawPtr]; omega
      simp [ready,controlState,sumPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        Function.update_of_ne,outside₁,outside₂,outside₃]
    rw [nat,keep _ f₁ f₂]
    simp [first,controlState,zeroSamplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,f₁,f₂]
  have initialBasis : BasisStored f g ready := by
    apply store_frame_of_sample stored controls
    intro i hi
    change mid.fields i=s.fields i
    change archivedFieldBase w ≤ i at hi
    apply other
    right
    dsimp only [sampleBase]
    omega
  have start : SumAt f g c ready (entry+10) 0 := by
    have natMid (j : ℕ) (x : j≠zeroPtr) (y : j≠zeroLen) : mid.naturals j=s.naturals j := by
      rw [keep _ x y]
      simp [first,controlState,zeroSamplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        Function.update_of_ne,x,y]
    have d0 := (natMid ctlZero (by decide) (by decide)).trans stored.zero
    have basis := (natMid basisDataReg (by decide) (by decide)).trans stored.fieldBase
    have wide := (natMid degreeWidthReg (by decide) (by decide)).trans stored.width
    have draws := (natMid drawBaseReg (by decide) (by decide)).trans stored.draw
    refine ⟨?_,ended.live,initialBasis,?_,?_,?_,?_,?_⟩
    · rw [(controlledState_frame sumPorts mid).1,ended.pc]
      rfl
    · simp [ready,controlState,sumPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    · simp [ready,controlState,sumPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,basis,wide,rowOffset]
    · simp [ready,controlState,sumPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,d0,draws]
    · intro j
      change mid.fields (drawBase w+j)=_
      exact (other _ (.inr (by dsimp only [sampleBase,drawBase]; omega))).trans (sampled j)
    · intro j hj
      rw [partialSample_zero,coeff_zero]
      exact zeros j hj
  obtain ⟨z,step₄,endAt,keepz,framez,costz,extentz⟩ :=
    sum_loop_run P (entry+10) 0 r f g c ready locTail start rle size (by omega)
  have tick : DetPath P s z (sumBodyTicks f g) := by
    simpa [sumBodyTicks,rowOffset] using (step₁.trans (step₂.trans (step₃.trans step₄)))
  refine ⟨z,tick,endAt,?_,?_,?_,?_⟩
  · intro j n₁ n₂
    have outside : j < rowIndex ∨ rowRemaining < j := by
      dsimp only [zeroPtr,rowIndex] at *
      omega
    exact (keepz j outside).trans (controls j n₁ n₂)
  · intro j n₁ n₂
    exact (framez j n₁ n₂).trans (other j n₁)
  · change z.fieldOps=s.fieldOps+2*(rowOffset g w r-w)
    change z.fieldOps=mid.fieldOps+2*(rowOffset g w r-rowOffset g w 0) at costz
    rw [costz,ops,show rowOffset g w 0=w by simp [rowOffset]]
    rfl
  · have l : sampleBase w+w ≤ archivedFieldBase w+rowOffset g w r := by
      dsimp only [sampleBase]
      omega
    change z.fieldSpace ≤ max s.fieldSpace (archivedFieldBase w+rowOffset g w r)
    apply extentz.trans
    refine max_le ?_ (le_max_right _ _)
    change mid.fieldSpace ≤ _
    exact extent.trans (max_le (le_max_left _ _) (l.trans (le_max_right _ _)))


theorem det_path_space_mono {F : Type*} [Field F] [Fintype F] {P : Program}
    {s z : State F} {ticks : ℕ} (p : DetPath P s z ticks) : s.fieldSpace≤z.fieldSpace := by
  induction p with
  | nil => exact le_rfl
  | @cons s m z n op fetch tick rest ih =>
    have actual : (m,0)∈(countedRandomStep P (s,0)).support := by
      rw [counted_det s 0 fetch,tick]
      simp
    exact (counted_step_resources P (s,0) (m,0) actual).1.trans ih

set_option maxHeartbeats 2800000 in
theorem basis_sample_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (entry draws : ℕ) (s : State F)
    (loc : Placed P entry (basisSampleCode entry)) (pc : s.pc=entry) (live : s.status=.running)
    (stored : BasisStored f g s) (rle : r ≤ f.natDegree+1)
    (size : ∀ j < r, rowWidth g j ≤ f.natDegree+1) :
    ∃ result : (Fin r → F) → State F,
      continueCountedKernel P (basisSampleTicks f g) (s,draws)=
        (PMF.uniformOfFintype (Fin r → F)).map (fun c => (result c,draws+r)) ∧
      ∀ c, BasisSampled f g c s (result c) entry := by
  classical
  let w := f.natDegree+1
  change r ≤ w at rle
  have bigW : 0 < w := by unfold w; omega
  have spaceOrder : 84*w ≤ archivedFieldBase w := bank_order w bigW
  unfold basisSampleCode at loc
  obtain ⟨init,rest⟩ := placed_append loc
  obtain ⟨draw,body⟩ := placed_append rest
  have bodyLoc : Placed P (entry+9) (sumBodyCode (entry+9)) := body
  let start := controlState samplePorts s
  have path : DetPath P s start 3 := control_run P _ _ _ init pc live
  have go : start.status=.running := live
  have atDraw : start.pc=entry+3 := by rw [(controlledState_frame samplePorts s).1,pc]; rfl
  have base : start.naturals 61=drawBase w := by
    simp [start,controlState,samplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,stored.draw,stored.zero,w]
  have limit : start.naturals 60=drawBase w+r := by
    simp [start,controlState,samplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      stored.draw,stored.count,stored.zero,w]
  have zero : start.naturals 62=0 := by
    simp [start,controlState,samplePorts,NatCommand.apply,NatCommand.effect]
  have law := drawWindowCode_law P start (entry+3) (entry+9) (drawBase w) r draws
    atDraw go base zero limit (fun j hj => draw j hj)
  let atWord (c : Fin r → F) := drawnWindow start (entry+3) (entry+9) (drawBase w) c
  have drawLaw : continueCountedKernel P (3+(4*r+3)) (s,draws)=
      (PMF.uniformOfFintype (Fin r → F)).map (fun c => (atWord c,draws+r)) := by
    rw [continuation_add,path.counted,PMF.pure_bind,←advance_pure_eq_continuation]
    exact law
  have onEach (c : Fin r → F) : ∃ z, DetPath P (atWord c) z (sumBodyTicks f g) ∧
      BasisSampled f g c s z entry := by
    obtain ⟨newData,others⟩ := drawnWindow_cells start (entry+3) (entry+9) (drawBase w) c
    obtain ⟨whereAt,stillLive,income,room,ns⟩ := drawnWindow_controls start (entry+3) (entry+9) (drawBase w) c
    have archRegs : sampleRegisterFrame s (atWord c) := by
      intro j out _
      rw [ns j (by omega) (by omega)]
      have a : j≠60 := by omega
      have b : j≠61 := by omega
      have d : j≠62 := by omega
      simp [start,controlState,samplePorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        Function.update_of_ne,a,b,d]
    have archFields (i : ℕ) (safely : archivedFieldBase w ≤ i) :
        (atWord c).fields i=s.fields i := others i (.inr (by dsimp only [drawBase]; omega))
    have table : BasisStored f g (atWord c) := store_frame_of_sample stored archRegs archFields
    obtain ⟨z,detRun,out,regs,frame,cost,space⟩ :=
      sum_body_run f g c P (entry+9) (atWord c) bodyLoc whereAt (stillLive.trans live) table newData rle size
    have extent : (atWord c).fieldSpace≤max s.fieldSpace (archivedFieldBase w+rowOffset g w r) := by
      change (atWord c).fieldSpace ≤ _
      rw [room]
      unfold drawWindowPeak
      split
      · exact le_max_left _ _
      · apply max_le (le_max_left _ _)
        apply le_trans ?_ (le_max_right _ _)
        dsimp only [drawBase]
        omega
    refine ⟨z,detRun,⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using out.pc,out.live,out.stored,
      ?_,?_,space.trans (max_le extent (le_max_right _ _)),?_,?_,?_⟩⟩
    · intro j small
      rw [←partialSample_final g c]
      exact out.accum j small
    · rw [cost,income]
      rfl
    · intro positive
      apply (show sampleBase w+w ≤ (atWord c).fieldSpace from ?_).trans (det_path_space_mono detRun)
      rw [room,drawWindowPeak,if_neg (by omega : r≠0)]
      apply le_trans ?_ (le_max_right _ _)
      dsimp only [sampleBase,drawBase]
      omega
    · intro i h h'
      exact (regs i h h').trans (archRegs i h h')
    · intro i outSample outDraw notTemp
      exact (frame i outSample notTemp).trans (others i outDraw)
  choose output certified using onEach
  refine ⟨output,?_,fun c => (certified c).2⟩
  unfold basisSampleTicks
  rw [continuation_add,drawLaw,PMF.bind_map]
  simp only [Function.comp_def]
  have exactEach (c : Fin r → F) := (certified c).1.counted (draws+r)
  simp only [exactEach]
  change (PMF.uniformOfFintype (Fin r → F)).bind
    (PMF.pure ∘ fun c => (output c,draws+r)) = _
  rw [PMF.bind_pure_comp]

end ANTLocal.Ch20.Berlekamp.Machine
end
