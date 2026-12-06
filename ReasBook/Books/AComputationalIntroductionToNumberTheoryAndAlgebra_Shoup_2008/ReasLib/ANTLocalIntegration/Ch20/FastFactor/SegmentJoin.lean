/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentPair
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TraceNormSegments
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B1Machine
open ANTLocal.Ch20.Berlekamp.B2Machine

abbrev segmentInput := 753

def segmentPorts : List NatCommand :=
  [.mul seriesStride hornerWidth hornerWidth, .add segmentInput hornerCoeffs seriesStride]

def segmentNormCode (e : ℕ) : Program :=
  controlCode segmentPorts ++ (bankCopyCode (e+2) segmentInput 21 ++ deterministic (rowMultiplyCode (e+11)))

def segmentTracePorts : List NatCommand :=
  [.mul seriesStride hornerWidth hornerWidth, .add rowSource hornerCoeffs seriesStride,
   .copy rowTarget 18, .copy rowRemaining 17, .add drawPtr 17 17, .add drawPtr drawPtr ctlOne]

def segmentTraceCode (e : ℕ) : Program :=
  controlCode segmentTracePorts ++ ([det (.fieldConst drawPtr 1)] ++ rowUpdateCode (e+7))

/-- Shared postcondition of the physical trace and norm joins. The modulus and the
zero product bank are ready for a subsequent modular-composition call. -/
structure SegmentResult {F : Type*} [Field F] (s : State F) (e : ℕ) (f x : F[X]) : Prop where
  pc : s.pc=e
  live : s.status=.running
  ctrl : RowControls s f.natDegree
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  acc : ∀ j < f.natDegree, s.fields (3*f.natDegree+1+j)=x.coeff j
  modulus : ∀ j < f.natDegree, s.fields j=f.coeff j
  clear : ∀ j < 2*f.natDegree, s.fields (6*f.natDegree+1+j)=0

set_option maxRecDepth 8192 in
theorem segment_norm_run_framed {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f giant a b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (as_ : a.natDegree < f.natDegree) (bs : b.natDegree < f.natDegree)
    (loc : Placed P e (segmentNormCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : HornerAt s e src p temp h 0 f giant b)
    (left : ∀ j < f.natDegree, s.fields (p+h*h+j)=a.coeff j) (hp : 9*f.natDegree+3 ≤ p) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+79) f ((a*b)%ₘf) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → z.fields i=s.fields i) ∧
             (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
             z.fieldOps=s.fieldOps+4*f.natDegree*f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (p+h*h+f.natDegree) := by
  let d := f.natDegree
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨ports,rest⟩ := placed_append loc
  obtain ⟨copy,mul⟩ := placed_append rest
  let u := controlState segmentPorts s
  have front : DetPath P s u 2 := control_run P e _ s ports st.pc st.go
  have nu (i) (a : i ≠ segmentInput) (b : i ≠ seriesStride) : u.naturals i=s.naturals i := by
    simp [u,segmentPorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b]
  have fromU : u.naturals segmentInput=p+h*h := by
    simp [u,segmentPorts,controlState,NatCommand.apply,NatCommand.effect,st.width,st.coeff]
  obtain ⟨v,path,vpc,go,nv,target,frame,feeV,spaceV⟩ :=
    bank_copy P (e+2) segmentInput 21 (p+h*h) (d+1) d u copy
      (by simp [u,segmentPorts,controlState,NatCommand.apply,st.pc,Nat.add_assoc]) st.go fromU
      ((nu _ (by decide) (by decide)).trans st.ctrl.generator) (by decide)
      ((nu _ (by decide) (by decide)).trans st.ctrl.width)
      ((nu _ (by decide) (by decide)).trans st.zero) ((nu _ (by decide) (by decide)).trans st.one)
      (.inr (by dsimp only [d]; omega))
  have atV := RadicalProduct.advance_path I (front.trans path) (t:=t) entry
  let t' := t+(2+(3+(6*d+1)))
  change FieldRAM.run raw I t'=v at atV
  have keep (i) (ok : i ≠ moveSrc ∧ i ≠ moveDst ∧ i ≠ moveCount ∧ i ≠ segmentInput ∧ i ≠ seriesStride) :
      v.naturals i=s.naturals i :=
    (nv i ok.1 ok.2.1 ok.2.2.1).trans (nu i ok.2.2.2.1 ok.2.2.2.2)
  have controls : RowControls v d := by
    constructor
    all_goals rw [keep _ (by decide)]
    all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
      exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
  have fetch (j) (hj : j < 68) : raw[(e+11)+j]?=(rowMultiplyCode (e+11))[j]? := by
    have bound : j < (rowMultiplyCode (e+11)).length := by rwa [rowMultiplyCode_length]
    rw [List.getElem?_eq_getElem bound]
    exact det_fetch (placed_det mul (List.getElem?_eq_getElem bound))
  have fv (i) (hi : i < d+1 ∨ d+1+d ≤ i) : v.fields i = s.fields i := frame i hi
  obtain ⟨pc,running,fee,space,regs,out,clear,far⟩ := rowMultiply_correct raw I t' (e+11) d
    f a b fetch (atV ▸ vpc.trans (by omega)) (atV ▸ go) (atV ▸ controls) hm rfl hd as_ bs
    (fun i hi => atV ▸ (fv _ (.inr (by omega))).trans (st.acc i hi))
    (fun i hi => atV ▸ (target i hi).trans (left i hi))
    (fun i hi => atV ▸ (fv _ (.inl (by omega))).trans (st.modulus i hi))
    (fun i hi => atV ▸ (fv _ (.inr (by omega))).trans (st.clear i hi))
  let z := FieldRAM.run raw I (t'+rowMultiplyFuel d)
  have nr (i) (lo : 14 ≤ i) (ok : i ≠ moveSrc ∧ i ≠ moveDst ∧ i ≠ moveCount ∧ i ≠ segmentInput ∧ i ≠ seriesStride) :
      z.naturals i = s.naturals i := (regs i lo).trans (atV ▸ keep i ok)
  refine ⟨2+(3+(6*d+1))+rowMultiplyFuel d,?_⟩; dsimp only
  rw [show t+(2+(3+(6*d+1))+rowMultiplyFuel d)=t'+rowMultiplyFuel d by dsimp [t']; omega]
  refine ⟨⟨pc.trans (by omega),running,?_,(nr _ (by decide) (by decide)).trans st.zero,
    (nr _ (by decide) (by decide)).trans st.one,?_,?_,clear⟩,?_,?_,?_,?_⟩
  · constructor
    all_goals rw [nr _ (by decide) (by decide)]
    all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
      exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
  · intro i hi
    simpa only [mul_comm b a] using out i hi
  · intro i hi
    exact (far _ (.inl (by omega)) (.inl (by omega)) (by omega) (by omega)).trans
      (atV ▸ (fv _ (.inl (by omega))).trans (st.modulus i hi))
  · intro i hi
    change 9*d+3 ≤ i at hi
    exact (far _ (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)).trans
      (atV ▸ fv _ (.inr (by omega)))
  · intro i hi
    apply nr i (by omega)
    simp only [moveSrc,moveDst,moveCount,segmentInput,seriesStride]; omega
  · rw [atV,feeV] at fee; exact fee
  · rw [atV] at space
    change v.fieldSpace ≤ max s.fieldSpace (max (p+h*h+d) (d+1+d)) at spaceV
    exact space.trans (by dsimp only [d] at *; omega)

theorem segment_norm_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f giant a b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (as_ : a.natDegree < f.natDegree) (bs : b.natDegree < f.natDegree)
    (loc : Placed P e (segmentNormCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : HornerAt s e src p temp h 0 f giant b)
    (left : ∀ j < f.natDegree, s.fields (p+h*h+j)=a.coeff j) (hp : 9*f.natDegree+3 ≤ p) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+79) f ((a*b)%ₘf) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → z.fields i=s.fields i) ∧
             z.fieldOps=s.fieldOps+4*f.natDegree*f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (p+h*h+f.natDegree) := by
  obtain ⟨n,r,field,_,fee,space⟩ := segment_norm_run_framed P I t e src p temp h
    f giant a b hm hd as_ bs loc s entry st left hp
  exact ⟨n,r,field,fee,space⟩



set_option maxRecDepth 8192 in
theorem segment_trace_run_framed {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f giant a b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (as_ : a.natDegree < f.natDegree) (bs : b.natDegree < f.natDegree)
    (loc : Placed P e (segmentTraceCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src p temp h 0 f giant b)
    (left : ∀ j < f.natDegree, s.fields (p+h*h+j) = a.coeff j) (hp : 9*f.natDegree+3 ≤ p)
    (ht : p+h*h+f.natDegree ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+14) f ((a+b)%ₘf) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i ≠ temp → z.fields i = s.fields i) ∧
             (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
             z.fieldOps = s.fieldOps+2*f.natDegree ∧ z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  let d := f.natDegree
  let u := controlState segmentTracePorts s
  let v := FieldRAM.nextField u (2*d+1) (1:F) [] 0
  obtain ⟨setup, rest⟩ := placed_append loc
  obtain ⟨constant, run⟩ := placed_append rest
  have prep : DetPath P s u 6 := control_run P e _ s setup st.pc st.go
  have pcU : u.pc = e+6 := by
    simp [u,segmentTracePorts,controlState,NatCommand.apply,st.pc,Nat.add_assoc]
  have factor : u.naturals drawPtr = 2*d+1 := by
    simp [u,segmentTracePorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      st.ctrl.width,st.one,d,two_mul]
  have nu (i) (hi : i≠seriesStride ∧ i≠rowSource ∧ i≠rowTarget ∧ i≠rowRemaining ∧ i≠drawPtr) :
      u.naturals i=s.naturals i := by
    simp [u,segmentTracePorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2]
  have fetch : P[e+6]? = some (det (.fieldConst drawPtr 1)) :=
    constant 0 (by simp)
  have op : DetPath P u v 1 := by
    apply DetPath.one (by simpa only [pcU] using fetch)
    simp [FieldRAM.step,pcU,show u.status=.running from st.go,det_fetch fetch,factor,v]
  have ready : RowAt v (e+7) (p+h*h) (3*d+1) (2*d+1) temp d := by
    refine ⟨?_,st.go,?_,?_,factor,(nu _ (by decide)).trans st.scratch,?_,
      (nu _ (by decide)).trans st.zero,(nu _ (by decide)).trans st.one⟩
    · change u.pc+1=e+7; omega
    · change u.naturals rowSource=p+h*h
      simp [u,segmentTracePorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        st.width,st.coeff]
    · change u.naturals rowTarget=3*d+1
      simp [u,segmentTracePorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        st.ctrl.accumulator,st.zero,d]
    · change u.naturals rowRemaining=d
      simp [u,segmentTracePorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        st.ctrl.width,st.zero,d]
  change 9*d+3 ≤ p at hp; change p+h*h+d ≤ temp at ht
  obtain ⟨z,path,done_,keep,fee,space,value,far⟩ :=
    row_update_run P (e+7) (p+h*h) (3*d+1) (2*d+1) temp d v run ready
      (.inr (by omega)) (.inl (by omega)) (.inr (by omega)) (.inr ht) (by omega)
  have frame (i) (lo : i < 3*d+1 ∨ 3*d+1+d ≤ i) (a : i≠2*d+1) (b : i≠temp) :
      z.fields i = s.fields i := by
    rw [far i lo b]; exact Function.update_of_ne a _ _
  have regs (i) (ok : i≠seriesStride ∧ i≠rowSource ∧ i≠rowTarget ∧ i≠rowRemaining ∧ i≠drawPtr) :
      z.naturals i=s.naturals i := (keep i ok.2.1 ok.2.2.1 ok.2.2.2.1).trans (nu i ok)
  have atZ := RadicalProduct.advance_path I (prep.trans (op.trans path)) (t:=t) entry
  refine ⟨6+(1+(7*d+1)),?_⟩; dsimp only; rw [atZ]
  refine ⟨⟨done_.pc.trans (by omega),done_.live,?_,(regs _ (by decide)).trans st.zero,
    (regs _ (by decide)).trans st.one,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · constructor
    all_goals rw [regs _ (by decide)]
    all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
      exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
  · intro j hj
    change j < d at hj
    have deg := degree_lt_degree ((natDegree_add_le a b).trans_lt (max_lt as_ bs))
    rw [(modByMonic_eq_self_iff hm).mpr deg,Polynomial.coeff_add]
    rw [value j hj]
    have va : v.fields (p+h*h+j) = a.coeff j :=
      (Function.update_of_ne (by omega : p+h*h+j≠2*d+1) _ _).trans (left j hj)
    have vb : v.fields (3*d+1+j) = b.coeff j :=
      (Function.update_of_ne (by omega : 3*d+1+j≠2*d+1) _ _).trans (st.acc j hj)
    rw [va,vb,show v.fields (2*d+1)=1 from Function.update_self ..,one_mul,add_comm]
  · intro j hj
    change j < d at hj
    exact (frame _ (.inl (by omega)) (by omega) (by omega)).trans (st.modulus j hj)
  · intro j hj
    change j < 2*d at hj
    exact (frame _ (.inr (by omega)) (by omega) (by omega)).trans (st.clear j hj)
  · intro i hi ne
    change 9*d+3 ≤ i at hi
    exact frame _ (.inr (by omega)) (by omega) ne
  · intro i hi
    apply regs i
    simp only [seriesStride,rowSource,rowTarget,rowRemaining,drawPtr]; omega
  · change z.fieldOps = s.fieldOps+0+2*d at fee; exact fee
  · have sv : v.fieldSpace = max s.fieldSpace (2*d+1+1) := rfl
    exact space.trans (by rw [sv]; omega)

theorem segment_trace_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f giant a b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (as_ : a.natDegree < f.natDegree) (bs : b.natDegree < f.natDegree)
    (loc : Placed P e (segmentTraceCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src p temp h 0 f giant b)
    (left : ∀ j < f.natDegree, s.fields (p+h*h+j) = a.coeff j) (hp : 9*f.natDegree+3 ≤ p)
    (ht : p+h*h+f.natDegree ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+14) f ((a+b)%ₘf) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i ≠ temp → z.fields i = s.fields i) ∧
             z.fieldOps = s.fieldOps+2*f.natDegree ∧ z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  obtain ⟨n,r,field,_,fee,space⟩ := segment_trace_run_framed P I t e src p temp h
    f giant a b hm hd as_ bs loc s entry st left hp ht
  exact ⟨n,r,field,fee,space⟩


end ANTLocal.Ch20.FastFactor
end
