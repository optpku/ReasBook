/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.CallerSave
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

def trialGeometryCode (e : ℕ) : Program :=
  controlCode backupRegs ++ (controlCode [.copy 60 120] ++ (deterministic (sqrtControlCode (e+13)) ++
    (controlCode trialLayoutPorts ++ controlCode trialPowerPorts)))

attribute [local irreducible] FieldRAM.run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem trial_geometry_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e W d k q : ℕ) (s : State F) (pc : s.pc=e) (live : s.status=.running)
    (dd : s.naturals 120=d) (sw : s.naturals 200=W) (kk : s.naturals 201=k) (qq : s.naturals 202=q)
    (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (loc : Placed P e (trialGeometryCode e)) :
    let h := d.sqrt+1
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc=e+60 ∧ z.status=.running ∧ TrialPorts z d k q ∧
             SegmentLayout z (trialSrc W d) (trialCoef W d h) h ∧ z.naturals 754=8*(h*h) ∧
             CallerBackup s z ∧ (∀ i, 10000 ≤ i → z.naturals i=s.naturals i) ∧
             z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let raw := RandomFieldRAM.deterministicCode P
  let h := d.sqrt+1
  obtain ⟨save,rest⟩ := placed_append loc
  obtain ⟨load,rest⟩ := placed_append rest
  obtain ⟨sqrt,rest⟩ := placed_append rest
  obtain ⟨layout,ports⟩ := placed_append rest
  let u := controlState backupRegs s
  have a : DetPath P s u 12 := control_run P e _ s save pc live
  have uf := controlledState_frame backupRegs s
  have backup : CallerBackup s u := (caller_save s zero).1
  have saved := (caller_save s zero).2
  let v := controlState [.copy 60 120] u
  have pcU : u.pc=e+12 := uf.1.trans (by rw [pc];rfl)
  have step : DetPath P u v 1 := control_run P (e+12) _ u load pcU (uf.2.1.trans live)
  have atV := RadicalProduct.advance_path I (a.trans step) entry
  have regV (i) (ne : i ≠ 60) (outside : i < 1100 ∨ 1333 < i) : v.naturals i=s.naturals i :=
    (Function.update_of_ne ne _ _).trans (saved i outside)
  have backV : CallerBackup s v :=
    backup.keep (fun i hi => Function.update_of_ne (by omega : i ≠ 60) _ _)
  have dv : v.naturals 60=d := by
    change u.naturals 120+u.naturals ctlZero=d
    rw [saved 120 (.inl (by decide)),saved ctlZero (.inl (by decide)),dd,zero,Nat.add_zero]
  have fetch (j) (hj : j < 7) : raw[(e+13)+j]?=(sqrtControlCode (e+13))[j]? := by
    have b : j < (sqrtControlCode (e+13)).length := hj
    rw [List.getElem?_eq_getElem b];exact det_fetch (placed_det sqrt (List.getElem?_eq_getElem b))
  have pcV : v.pc=e+13 := by change u.pc+1=_;omega
  obtain ⟨here,go,_,block,_,fy,fee,space,ny⟩ := sqrt_control_run raw I (t+13) (e+13) d fetch
    (atV ▸ pcV) (atV ▸ uf.2.1.trans live) (atV ▸ dv)
  let t' := t+13+2+4*d.sqrt+3
  let y := FieldRAM.run raw I t'
  have old (i) (ok : i ≠ 60 ∧ i ≠ 63 ∧ i ≠ 64 ∧ i ≠ 85 ∧ i ≠ 86) (outside : i < 1100 ∨ 1333 < i) :
      y.naturals i=s.naturals i := (ny i ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2).trans
      (atV ▸ regV i ok.1 outside)
  let z := controlState trialLayoutPorts y
  have l : DetPath P y z 19 := control_run P (e+20) _ y layout (here.trans (by omega)) go
  have lF := controlledState_frame trialLayoutPorts y
  obtain ⟨L,nu⟩ := trial_layout_ports y W d h
    ((old _ (by decide) (.inl (by decide))).trans sw) ((old _ (by decide) (.inl (by decide))).trans dd)
    block ((old _ (by decide) (.inl (by decide))).trans zero)
  have zOld (i) (ok : i ≠ 60 ∧ i ≠ 63 ∧ i ≠ 64 ∧ i ≠ 85 ∧ i ≠ 86 ∧ i < 754) : z.naturals i=s.naturals i :=
    (nu i (by omega) (.inl (by omega))).trans (old i ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1⟩ (.inl (by omega)))
  let w := controlState trialPowerPorts z
  have qst : DetPath P z w 21 := control_run P (e+39) _ z ports (lF.1.trans (by
    change y.pc+19=e+39;change y.pc=(e+13)+7 at here;omega)) (lF.2.1.trans go)
  obtain ⟨T,width,lz,fr⟩ := trial_power_ports z d k q _ _ _ L
    ((zOld _ (by decide)).trans dd) ((zOld _ (by decide)).trans kk) ((zOld _ (by decide)).trans qq)
    ((zOld _ (by decide)).trans zero) ((zOld _ (by decide)).trans one)
  have backY : CallerBackup s y := backV.keep (fun i hi => (ny i (by omega) (by omega) (by omega) (by omega)).trans
    (by rw [atV]))
  have backZ : CallerBackup s z := backY.keep (fun i hi => nu i (by omega) (.inr (by omega)))
  have endAt := RadicalProduct.advance_path I (l.trans qst) (t:=t') rfl
  refine ⟨13+2+4*d.sqrt+3+(19+21),?_⟩; dsimp only
  rw [show t+(13+2+4*d.sqrt+3+(19+21))=t'+(19+21) by dsimp [t'];omega,endAt]
  have wf := controlledState_frame trialPowerPorts z
  refine ⟨wf.1.trans (by change z.pc+21=e+60;have zp : z.pc=y.pc+19 := lF.1;change y.pc=(e+13)+7 at here;omega),
    wf.2.1.trans (lF.2.1.trans go),T,lz,width,backZ.keep fr,?_,?_,?_,?_⟩
  · intro i hi;exact (fr i (by omega)).trans ((nu i (by omega) (.inr (by omega))).trans (old i (by omega) (.inr (by omega))))
  · exact wf.2.2.1.trans (lF.2.2.1.trans (fy.trans (atV ▸ uf.2.2.1)))
  · exact wf.2.2.2.1.trans (lF.2.2.2.1.trans (fee.trans (atV ▸ uf.2.2.2.1)))
  · exact wf.2.2.2.2.trans (lF.2.2.2.2.trans (space.trans (atV ▸ uf.2.2.2.2)))

end ANTLocal.Ch20.FastFactor
end
