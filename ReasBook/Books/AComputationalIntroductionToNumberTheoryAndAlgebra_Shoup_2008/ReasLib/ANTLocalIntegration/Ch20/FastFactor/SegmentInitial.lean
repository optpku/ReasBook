/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.StartSegments
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TrialGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampleBanks
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentPower
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp

def segmentInitialCode (kind : SegmentKind) (e : ℕ) : Program :=
  trialGeometryCode e ++ (sampleBanksCode (e+60) ++
    (segmentPowerCode (e+86) ++ bankPlanCode (e+241) (firstPlan kind)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem sampled_initial_segments {F : Type*} [Field F] (kind : SegmentKind) (P : Program)
    (I : FieldRAM.Input F) (t e W k q : ℕ) (f a : F[X]) (s : State F)
    (hm : f.Monic) (hd : 1 < f.natDegree) (hq : 0 < q)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (loc : Placed P e (segmentInitialCode kind e)) (pc : s.pc=e) (live : s.status=.running)
    (dd : s.naturals 120=f.natDegree) (sw : s.naturals 200=W)
    (kk : s.naturals 201=k) (qq : s.naturals 202=q)
    (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1)
    (mem : ∀ j < f.natDegree+1, s.fields j=f.coeff j)
    (sample : ∀ j < f.natDegree, s.fields (f.natDegree+1+j)=a.coeff j) :
    let d := f.natDegree
    let h := d.sqrt+1
    let src := trialSrc W d
    let p := trialCoef W d h
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentLoopAt z (e+268) src p h f (((X^q)%ₘf),a) (X,kind.start) ∧
             z.naturals 799=k ∧ z.naturals 800=1 ∧ z.naturals 801=2 ∧
             CallerBackup s z ∧ (∀ i, 10000 ≤ i → z.naturals i=s.naturals i) ∧
             (∀ i, 9*d+3 ≤ i → i < src → z.fields i=s.fields i) ∧
             z.fieldOps=s.fieldOps+q.size*(8*d*d) ∧ z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) := by
  let d := f.natDegree
  let h := d.sqrt+1
  let src := trialSrc W d
  let p := trialCoef W d h
  let raw := RandomFieldRAM.deterministicCode P
  have fit : d ≤ h*h := (Nat.lt_succ_sqrt d).le
  have hs : 9*d+3 ≤ src := by dsimp [src,trialSrc];omega
  have hp : src ≤ p := by dsimp [src,p,trialCoef];omega
  obtain ⟨geo,rest⟩ := placed_append loc
  obtain ⟨banks,rest⟩ := placed_append rest
  obtain ⟨power,save⟩ := placed_append rest
  obtain ⟨n,pcG,goG,T,L,count,backup,natG,fieldG,feeG,spaceG⟩ :=
    trial_geometry_run P I t e W d k q s pc live dd sw kk qq zero one entry geo
  let u := FieldRAM.run raw I (t+n)
  change SegmentLayout u src p h at L
  obtain ⟨m,v,load,pcV,liveV,regsV,memV,seedV,blankV,gapV,natV,prodV,zeroV,oneV,feeV,spaceV⟩ :=
    sampled_banks_run P (e+60) src p h k q f a u hd fit (hs.trans hp) pcG goG L T count
      (fun i hi => (congrFun fieldG _).trans (mem i hi))
      (fun i hi => (congrFun fieldG _).trans (sample i hi)) banks
  have atV := RadicalProduct.advance_path I load (t:=t+n) rfl
  obtain ⟨b,pcY,goY,regsY,memY,natY,fieldY,feeY,spaceY⟩ :=
    segment_power_run P I (t+n+m) (e+86) q f v hm hd hq power atV (pcV.trans (by omega)) liveV regsV memV
  let y := FieldRAM.run raw I (t+n+m+b)
  have ly : SegmentLayout y src p h := (L.keep natV).keep (fun i hi => natY i (by omega))
  obtain ⟨c,z,init,ready,low,natZ,feeZ,spaceZ⟩ := start_segments_run kind P
    (e+241) src p h q f a y hd fit (hs.trans hp) (pcY.trans (by omega)) goY ly regsY memY
    ((natY _ (by decide)).trans prodV) ((natY _ (by decide)).trans zeroV) ((natY _ (by decide)).trans oneV)
    (fun i hi => (fieldY _ (by omega)).trans (seedV i hi))
    (fun i le lt nb => (fieldY i (by omega)).trans (blankV i le lt nb)) save
  have reach := RadicalProduct.advance_path I init (t:=t+n+m+b) rfl
  have keep (i) (hi : 753 < i) : z.naturals i=u.naturals i :=
    (natZ i hi).trans ((natY i (by omega)).trans (natV i hi))
  refine ⟨n+m+b+c,?_⟩;dsimp only;rw [show t+(n+m+b+c)=t+n+m+b+c by omega,reach]
  refine ⟨ready,(keep _ (by decide)).trans T.reverse,(keep _ (by decide)).trans T.numeral,
    (keep _ (by decide)).trans T.two,backup.keep (fun i hi => keep i (by omega)),
    fun i hi => (keep i (by omega)).trans (natG i hi),?_,?_,?_⟩
  · intro i hi lt
    change i < src at lt
    exact (low i (by omega)).trans ((fieldY i hi).trans ((gapV i hi (by omega)).trans (congrFun fieldG i)))
  · rw [feeZ,show y.fieldOps=v.fieldOps+_ from feeY,feeV,show u.fieldOps=s.fieldOps from feeG]
  · change v.fieldSpace ≤ max u.fieldSpace (p+8*(h*h)) at spaceV
    change y.fieldSpace ≤ max v.fieldSpace (9*d+3) at spaceY
    change u.fieldSpace=s.fieldSpace at spaceG
    exact spaceZ.trans (by change max y.fieldSpace (p+8*(h*h)) ≤ max s.fieldSpace (p+8*(h*h));omega)

end ANTLocal.Ch20.FastFactor
end
