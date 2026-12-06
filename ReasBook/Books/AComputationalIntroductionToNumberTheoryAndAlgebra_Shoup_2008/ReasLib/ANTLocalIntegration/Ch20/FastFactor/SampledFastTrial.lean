/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentInitial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentIterate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ClassifierTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine CantorZassenhaus Berlekamp Berlekamp.Machine

def sampledFastTrialCode (odd : Bool) (e ret : ℕ) : Program :=
  let kind := trialKind odd
  segmentInitialCode kind e ++ (iterateSegmentsCode kind (e+268) ++
    finishTrial odd (afterSegments kind (e+268)) ret)

def fastTrialLength (odd : Bool) : ℕ := if odd then 1571 else 1312

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem sampledFastTrial_length (odd : Bool) (e ret : ℕ) :
    (sampledFastTrialCode odd e ret).length=fastTrialLength odd := by
  have init (k) : (segmentInitialCode k e).length=268 := by cases k <;> rfl
  have loop (k) (c) : (iterateSegmentsCode k c).length=36+2*cycleLength k := by
    simp only [iterateSegmentsCode,List.length_append,segmentLoop_length]
    have l0 : (reverseBitsCode c).length=8 := rfl
    have l1 : (bankCopyCode (loopEnd k (c+8)) 788 18).length=9 := rfl
    have l2 : (controlCode restoreRegs).length=12 := rfl
    rw [l0,l1,l2];omega
  have endLen (b : Bool) (c) : (finishTrial b c ret).length=27+(if b then 324 else 195)+2 := by
    simp only [finishTrial,List.length_append,deterministic,List.length_map]
    have l0 : (classifierLoadCode c).length=27 := rfl
    have l1 : (returnBand ret).length=2 := rfl
    rw [l0,l1]
    cases b with
    | false => simp [traceTrialCode_length]
    | true =>
      have oddL : (oddTrialCode (c+27) (c+27+finishSize true)).length=324 := rfl
      simp only [if_true,oddL]
  change (segmentInitialCode (trialKind odd) e ++
    (iterateSegmentsCode (trialKind odd) (e+268) ++ finishTrial odd _ ret)).length=_
  rw [List.length_append,List.length_append,init,loop,endLen]
  cases odd <;> decide

def trialCost (odd : Bool) (d k q w : ℕ) : ℕ :=
  q.size*(8*d*d)+k.size*(2*cycleFee (trialKind odd) d (d.sqrt+1))+
    traceTrialBudget d (if odd then oddSteps q 1 else w)

def trialSpace (W d : ℕ) : ℕ :=
  let h := d.sqrt+1
  trialCoef W d h+8*(h*h)+1

noncomputable def trialDivisor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : Bool) (g : F[X]) (k : ℕ) (a : Fin g.natDegree → F) := monicGCD (oldValue odd g k a) g

structure FastTrialResult {F : Type*} [Field F] [Fintype F] [DecidableEq F] (odd : Bool)
    (s z : State F) (ret W k : ℕ) (g : F[X]) (a : Fin g.natDegree → F) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  leftMono : (trialDivisor odd g k a).Monic
  rightMono : (g/trialDivisor odd g k a).Monic
  product : trialDivisor odd g k a*(g/trialDivisor odd g k a)=g
  leftDegree : z.naturals 8=(trialDivisor odd g k a).natDegree
  rightDegree : (g/trialDivisor odd g k a).natDegree=g.natDegree-(trialDivisor odd g k a).natDegree
  leftCoefficients : ∀ j < g.natDegree+1, z.fields j=(trialDivisor odd g k a).coeff j
  rightCoefficients : ∀ j < g.natDegree+1-(trialDivisor odd g k a).natDegree,
    z.fields (10*g.natDegree+2+((trialDivisor odd g k a).natDegree+j))=(g/trialDivisor odd g k a).coeff j
  charge : z.fieldOps ≤ s.fieldOps+trialCost odd g.natDegree k (Fintype.card F) (fieldWidth F)
  space : z.fieldSpace ≤ max s.fieldSpace (trialSpace W g.natDegree)
  preservedFields : ∀ i, 11*g.natDegree+4 ≤ i → i < trialSrc W g.natDegree → z.fields i=s.fields i
  savedRegs : ∀ i∈savedCallerRegs, z.naturals i=s.naturals i
  tags : ∀ i, 10000 ≤ i → z.naturals i=s.naturals i
  zero : z.naturals ctlZero=s.naturals ctlZero
  one : z.naturals ctlOne=s.naturals ctlOne

attribute [local irreducible] FieldRAM.run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem sampled_fast_trial_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : Bool) (mode : if odd then 2 < ringChar F else ringChar F=2)
    (P : Program) (I : FieldRAM.Input F) (t e ret W k : ℕ)
    (g : F[X]) (a : Fin g.natDegree → F) (s : State F) (gm : g.Monic)
    (hk : 0 < k) (split : k < g.natDegree)
    (loc : Placed P e (sampledFastTrialCode odd e ret))
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s) (pc : s.pc=e) (live : s.status=.running)
    (ctl : AgendaControls s W k (Fintype.card F) 0 1) (width : s.naturals binaryWidthReg=fieldWidth F)
    (pr : TracePorts s g.natDegree) (mem : TraceMemory s g.natDegree g (ANTLocal.Ch18.boundedPolynomial a) 0) :
    ∃ ticks, FastTrialResult odd s (FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)) ret W k g a := by
  let kind := trialKind odd
  let d := g.natDegree
  let h := d.sqrt+1
  let q := Fintype.card F
  let src := trialSrc W d
  let p := trialCoef W d h
  let v := ANTLocal.Ch18.boundedPolynomial a
  let raw := RandomFieldRAM.deterministicCode P
  have hd : 1 < d := by change k < d at split;omega
  have high : 9*d+3 ≤ src := by unfold src trialSrc;omega
  have sep : src+h*d=p := rfl
  have fit : d ≤ h*h := (Nat.lt_succ_sqrt d).le
  have small : v.natDegree < d := degree_sample _ a (by omega)
  obtain ⟨init,rest⟩ := placed_append loc
  obtain ⟨iterate,finish⟩ := placed_append rest
  have l0 : (segmentInitialCode kind e).length=268 := by cases odd <;> rfl
  have l1 : e+268+(iterateSegmentsCode kind (e+268)).length=afterSegments kind (e+268) := by
    rw [afterSegments_eq]
    simp only [iterateSegmentsCode,List.length_append,segmentLoop_length]
    have a : (reverseBitsCode (e+268)).length=8 := rfl
    have b : (bankCopyCode (loopEnd kind (e+268+8)) 788 18).length=9 := rfl
    have c : (controlCode restoreRegs).length=12 := rfl
    rw [a,b,c];omega
  change Placed P (e+(segmentInitialCode kind e).length) _ at iterate
  rw [l0] at iterate
  change Placed P (e+(segmentInitialCode kind e).length+(iterateSegmentsCode kind (e+268)).length) _ at finish
  rw [l0,l1] at finish
  obtain ⟨i,ready,idx,num,two,backup,tagsI,gapI,feeI,spaceI⟩ :=
    sampled_initial_segments kind P I t e W k q g v s gm hd Fintype.card_pos entry init pc live
      pr.width ctl.stride ctl.common ctl.card ctl.zero ctl.one mem.modulus mem.sample
  let x := FieldRAM.run raw I (t+i)
  obtain ⟨h1,h0⟩ := initial_segments kind g v gm hd small
  obtain ⟨j,out,done_,semantic,saved,tagsJ,gapJ,feeJ,spaceJ⟩ :=
    iterate_segments_run kind P I (t+i) (e+268) src p h k g v _ _ s x gm (by omega) fit high sep.le
      ready backup idx num two h1 h0 iterate rfl
  let y := FieldRAM.run raw I (t+i+j)
  obtain ⟨l,pcZ,liveZ,lm,rm,prod,deg,rd,lc,rc,feeZ,spaceZ,frameZ,natsZ⟩ :=
    finish_trial_run odd mode P I (t+i+j) (afterSegments kind (e+268)) ret k g out.1 out.2 gm
      (by omega) a y semantic finish rfl done_
      ((saved _ (by decide)).trans ctl.common) ((saved _ (by decide)).trans ctl.card)
      ((saved _ (by decide)).trans width)
  let z := FieldRAM.run raw I (t+i+j+l)
  have regKeep (u) (hi : u∈savedCallerRegs ∨ u=ctlZero ∨ u=ctlOne ∨ 10000 ≤ u) :
      z.naturals u=y.naturals u := by
    apply natsZ
    all_goals simp only [savedCallerRegs,List.mem_cons,List.not_mem_nil,or_false,ctlZero,ctlOne,
      moveSrc,moveDst,moveCount,zeroPtr,zeroLen,savedBandDegree] at * <;> omega
  refine ⟨i+j+l,?_⟩;rw [show t+(i+j+l)=t+i+j+l by omega]
  refine ⟨pcZ,liveZ,lm,rm,prod,deg,rd,lc,rc,?_,?_,?_,?_,?_,?_,?_⟩
  · change z.fieldOps ≤ s.fieldOps+(_+_+_)
    change x.fieldOps=s.fieldOps+q.size*(8*d*d) at feeI
    change y.fieldOps ≤ x.fieldOps+k.size*(2*cycleFee kind d h) at feeJ
    change z.fieldOps ≤ y.fieldOps+_ at feeZ
    dsimp only [d,h,q,kind,v] at feeI feeJ feeZ ⊢
    omega
  · change x.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) at spaceI
    change y.fieldSpace ≤ max x.fieldSpace (p+8*(h*h)+1) at spaceJ
    change z.fieldSpace ≤ max y.fieldSpace (11*d+4) at spaceZ
    change z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)+1)
    have hh : 2 ≤ h := by dsimp [h];have z := Nat.sqrt_le_sqrt hd.le;simpa using z
    have cap := Nat.mul_le_mul_right d hh
    omega
  · intro i lo lt
    exact (frameZ i lo).trans ((gapJ i (by omega) lt).trans (gapI i (by omega) lt))
  · intro i hi;exact (regKeep i (.inl hi)).trans (saved i hi)
  · intro i hi;exact (regKeep i (.inr (.inr (.inr hi)))).trans ((tagsJ i hi).trans (tagsI i hi))
  · exact (regKeep _ (.inr (.inl rfl))).trans (done_.zero.trans ctl.zero.symm)
  · exact (regKeep _ (.inr (.inr (.inl rfl)))).trans (done_.one.trans ctl.one.symm)

end ANTLocal.Ch20.FastFactor
end
