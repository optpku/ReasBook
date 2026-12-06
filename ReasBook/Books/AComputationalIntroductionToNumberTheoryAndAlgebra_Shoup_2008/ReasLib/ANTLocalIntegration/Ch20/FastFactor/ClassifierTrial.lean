/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ClassifierLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentClassifier
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine CantorZassenhaus Berlekamp Berlekamp.Machine

def finishSize (odd : Bool) := if odd then 324 else 195
def returnBand (ret : ℕ) : Program := [det (.natAdd 201 savedBandDegree ctlZero),det (.jump ret)]
def finishTrial (odd : Bool) (e ret : ℕ) : Program := classifierLoadCode e ++
  (deterministic (if odd then oddTrialCode (e+27) (e+27+finishSize odd)
                  else traceTrialCode (e+27) (e+27+finishSize odd)) ++ returnBand ret)

def trialKind (odd : Bool) := if odd then SegmentKind.norm else SegmentKind.trace
noncomputable def oldValue {F : Type*} [Field F] [Fintype F] (odd : Bool) (g : F[X]) (k : ℕ)
    (a : Fin g.natDegree → F) := if odd then oddValue g k a else splitValue g k a

private theorem placed_raw {P : Program} {e : ℕ} {xs : FieldRAM.Program} (site : Placed P e (deterministic xs)) :
    ∀ j < xs.length,(RandomFieldRAM.deterministicCode P)[e+j]?=xs[j]? := by
  intro j hj
  simpa only [List.getElem?_eq_getElem hj] using det_fetch (placed_det site (List.getElem?_eq_getElem hj))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
-- The three placed code lengths are fixed independently of the input.
/-- Execute the short final classifier, GCD and exact division. Both branches
return the same polynomial pair that the original random trial would select
from this exact sample. The band degree is restored before the agenda resumes. -/
theorem finish_trial_run {F : Type*} [Field F] [Fintype F] [DecidableEq F] (odd : Bool)
    (char : if odd then 2<ringChar F else ringChar F=2)
    (P : Program) (I : FieldRAM.Input F) (t e ret k : ℕ) (g x r : F[X]) (gm : g.Monic)
    (hd : 0<g.natDegree) (a : Fin g.natDegree → F) (s : State F)
    (semantic : (trialKind odd).Represents g (AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a)) k (x,r))
    (loc : Placed P e (finishTrial odd e ret)) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : SegmentResult s e g r) (degree : s.naturals 201=k)
    (card : s.naturals 202=Fintype.card F) (wsize : s.naturals binaryWidthReg=fieldWidth F) :
    let d := g.natDegree
    let h := monicGCD (oldValue odd g k a) g
    let n := if odd then oddSteps (Fintype.card F) 1 else fieldWidth F
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
      z.pc=ret ∧ z.status=.running ∧ h.Monic ∧ (g/h).Monic ∧ h*(g/h)=g ∧
      z.naturals 8=h.natDegree ∧ (g/h).natDegree=d-h.natDegree ∧
      (∀ j < d+1,z.fields j=h.coeff j) ∧
      (∀ j < d+1-h.natDegree,z.fields (10*d+2+(h.natDegree+j))=(g/h).coeff j) ∧
      z.fieldOps ≤ s.fieldOps+traceTrialBudget d n ∧ z.fieldSpace ≤ max s.fieldSpace (11*d+4) ∧
      (∀ i,11*d+4 ≤ i → z.fields i=s.fields i) ∧
      ∀ i,132 ≤ i → i∉[moveSrc,moveDst,moveCount,zeroPtr,zeroLen,savedBandDegree] → z.naturals i=s.naturals i := by
  let d := g.natDegree
  let q := Fintype.card F
  let w := fieldWidth F
  let v := oldValue odd g k a
  let n := if odd then oddSteps q 1 else w
  let mid := e+27+finishSize odd
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨load,tail⟩ := placed_append (xs:=classifierLoadCode e) loc
  have ll : (classifierLoadCode e).length=27 := rfl
  rw [ll] at tail
  obtain ⟨trial,back⟩ := placed_append tail
  obtain ⟨l,b,path,pc,live,ports,mem,sw,one,qval,saved,free,space,extra,bframe⟩ :=
    classifier_load P e k q w g r gm s load st degree card wsize
  have atB : FieldRAM.run raw I (t+l)=b := RadicalProduct.advance_path I path entry
  have small : r.natDegree<d := by
    by_cases hz : r=0
    · simpa [hz,d] using hd
    · exact natDegree_lt_natDegree hz semantic.2.1
  have both : ∃ m, TraceTrialResult b (FieldRAM.run raw I (t+l+m)) mid d n g (monicGCD v g) := by
    cases odd with
    | false =>
      have site := placed_raw (xs:=traceTrialCode (e+27) mid) trial
      obtain ⟨m,end_⟩ := traceTrial_correct char raw I (t+l) (e+27) mid d w 1 g r site
        (atB ▸ pc) (atB ▸ live) (atB ▸ ports) (atB ▸ mem) (atB ▸ (by simpa using sw)) gm rfl hd small
      rw [atB,Nat.mul_one,trace_one_split gm char k a x r semantic] at end_
      exact ⟨m,end_⟩
    | true =>
      have site := placed_raw (xs:=oddTrialCode (e+27) mid) trial
      have q3 : 3≤q := by
        have j := Fintype.one_lt_card (α:=F)
        have parity := FiniteField.odd_card_of_char_ne_two (F:=F) (show 2<ringChar F from char).ne'
        change 3≤Fintype.card F;omega
      obtain ⟨m,end_⟩ := odd_trial_run raw I (t+l) (e+27) mid d q 1 g r site
        (atB ▸ pc) (atB ▸ live) (atB ▸ qval) (atB ▸ one) (atB ▸ ports) (atB ▸ mem) gm rfl hd small q3 (by decide)
      rw [atB,norm_one_split gm char k a x r semantic] at end_
      exact ⟨m,end_⟩
  obtain ⟨m,end_⟩ := both
  let c := FieldRAM.run raw I (t+l+m)
  have bp : Placed P mid (returnBand ret) := by
    have lens : (if odd then oddTrialCode (e+27) mid else traceTrialCode (e+27) mid).length=finishSize odd := by
      cases odd <;> rfl
    change Placed P (e+27+(deterministic (if odd then oddTrialCode (e+27) mid else traceTrialCode (e+27) mid)).length) _ at back
    simpa only [deterministic,List.length_map,lens,mid] using back
  have f0 : P[mid]?=some (det (.natAdd 201 savedBandDegree ctlZero)) := bp 0 (by change 0<2; decide)
  have f1 : P[mid+1]?=some (det (.jump ret)) := bp 1 (by change 1<2; decide)
  have cz : c.naturals ctlZero=0 := (end_.nats _ (by decide)).trans ((bframe _ (by decide) (by decide)).trans st.zero)
  have ck : c.naturals savedBandDegree=k := (end_.nats _ (by decide)).trans saved
  let u := FieldRAM.nextNat c 201 k
  let z := {u with pc:=ret}
  have cp : c.pc=mid := end_.pc
  have cl : c.status=.running := end_.live
  have p0 : DetPath P c u 1 := by
    apply DetPath.one (by simpa only [cp] using f0)
    simp [FieldRAM.step,cp,cl,det_fetch f0,ck,cz,u]
  have p1 : DetPath P u z 1 := by
    apply DetPath.one (by simpa only [u,FieldRAM.nextNat,cp] using f1)
    simp [u,z,FieldRAM.step,FieldRAM.nextNat,cp,cl,det_fetch f1]
  have step := RadicalProduct.advance_path I (p0.trans p1) (t:=t+l+m) (rfl : FieldRAM.run raw I (t+l+m)=c)
  refine ⟨l+m+2,?_⟩;dsimp only
  rw [show t+(l+m+2)=(t+l+m)+(1+1) by omega,step]
  refine ⟨rfl,cl,end_.leftMono,end_.rightMono,end_.product,?_,end_.rightDegree,end_.leftCoefficients,
    end_.rightCoefficients,?_,?_,fun i hi => (end_.frame i hi).trans (extra i (by omega)),?_⟩
  · exact end_.leftDegree
  · exact end_.charge.trans (by rw [free])
  · exact end_.space.trans (max_le (space.trans (max_le_max_left _ (by omega))) (le_max_right ..))
  · intro i hi unused
    by_cases eq : i=201
    · subst i;simpa [z,u,FieldRAM.nextNat] using degree.symm
    · change Function.update c.naturals 201 k i=s.naturals i
      rw [Function.update_of_ne eq]
      exact (end_.nats i hi).trans (bframe i hi (by simp only [List.mem_cons,not_or] at *;tauto))

end ANTLocal.Ch20.FastFactor
end
