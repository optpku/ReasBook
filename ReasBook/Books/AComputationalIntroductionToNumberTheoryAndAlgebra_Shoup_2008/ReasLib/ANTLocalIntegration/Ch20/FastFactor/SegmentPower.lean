/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TrialPorts
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusMachine.PowerControl

def segmentPowerCode (e : ℕ) : Program :=
  deterministic (highestMaskCode e) ++ deterministic (modularPowerCode (e+8))

/-- One modular X-to-q powering shared by all trace or norm merges of the trial.
The finite-field sample and compact factor queue stay outside this low scratch. -/
theorem segment_power_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e q : ℕ) (f : F[X]) (s : State F) (hm : f.Monic) (hd : 1 < f.natDegree) (hq : 0 < q)
    (loc : Placed P e (segmentPowerCode e)) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (pc : s.pc=e) (live : s.status=.running) (r : PowerRegs s f.natDegree q 0)
    (banks : PowerBanks s f.natDegree f X 1) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc=e+155 ∧ z.status=.running ∧ PowerRegs z f.natDegree q 0 ∧
             PowerBanks z f.natDegree f X ((X^q)%ₘf) ∧
             (∀ i, 44 ≤ i → z.naturals i=s.naturals i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → z.fields i=s.fields i) ∧
             z.fieldOps=s.fieldOps+q.size*(8*f.natDegree*f.natDegree) ∧
             z.fieldSpace ≤ max s.fieldSpace (9*f.natDegree+3) := by
  let raw := RandomFieldRAM.deterministicCode P
  let d := f.natDegree
  obtain ⟨mask,power⟩ := placed_append loc
  have getM (j) (hj : j < 8) : raw[e+j]?=(highestMaskCode e)[j]? := by
    have b : j < (highestMaskCode e).length := hj
    rw [List.getElem?_eq_getElem b]; exact det_fetch (placed_det mask (List.getElem?_eq_getElem b))
  have getP (j) (hj : j < 147) : raw[(e+8)+j]?=(modularPowerCode (e+8))[j]? := by
    have b : j < (modularPowerCode (e+8)).length := by rwa [modularPowerCode_length]
    rw [List.getElem?_eq_getElem b]; exact det_fetch (placed_det power (List.getElem?_eq_getElem b))
  obtain ⟨pcU,maxBit,frame⟩ := highestMask_correct (code:=raw) (input:=I) getM q t hq
    (entry ▸ pc) (entry ▸ live) (entry ▸ r.exp)
  let u := FieldRAM.run raw I (t+4+4*(q.size-1)+1)
  change maskFrame (FieldRAM.run raw I t) u at frame
  rw [show FieldRAM.run raw I t=s from entry] at frame
  have stable (i) (ok : i ≠ 15 ∧ i ≠ 40 ∧ i ≠ 42 ∧ i ≠ 43) :=
    frame.2.2.2.2 i ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  have maskU : u.naturals 15=powerMask q.size := by
    rw [maxBit];cases eq:q.size with
    | zero => have := Nat.size_pos.mpr hq;omega
    | succ n => simp [powerMask]
  have regs : PowerRegs u d q (powerMask q.size) := by
    constructor
    all_goals first | exact maskU | (rw [stable _ (by decide)];first
      | exact r.exp | exact r.width | exact r.acc | exact r.work | exact r.scratch | exact r.base
      | exact r.one | exact r.pick | exact r.out)
  have banksU : PowerBanks u d f X 1 := by
    exact ⟨fun j hj => (congrFun frame.2.1 _).trans (banks.modulus j hj),
      fun j hj => (congrFun frame.2.1 _).trans (banks.base j hj),
      fun j hj => (congrFun frame.2.1 _).trans (banks.unit j hj),
      fun j hj => (congrFun frame.2.1 _).trans (banks.acc j hj),
      fun j hj => (congrFun frame.2.1 _).trans (banks.workZero j hj),
      fun j hj => (congrFun frame.2.1 _).trans (banks.outZero j hj)⟩
  obtain ⟨done_,go,rZ,bZ,fee,space,natZ,memZ⟩ :=
    modularPower_framed_correct raw I (t+4+4*(q.size-1)+1) (e+8) d q f X getP
      (by change 1 < d at hd; omega) hm rfl (by simpa [d] using hd) pcU (frame.1.trans live) regs banksU
  refine ⟨4+4*(q.size-1)+1+q.size*powerRoundFuel d+2,?_⟩; dsimp only
  rw [show t+(4+4*(q.size-1)+1+q.size*powerRoundFuel d+2)=t+4+4*(q.size-1)+1+q.size*powerRoundFuel d+2 by omega]
  refine ⟨done_.trans (by omega),go,rZ,bZ,?_,?_,?_,?_⟩
  · intro i hi; exact (natZ i (by omega)).trans (stable i (by omega))
  · intro i hi; exact (memZ i hi).trans (congrFun frame.2.1 i)
  · exact fee.trans (congrArg (·+_) frame.2.2.1)
  · change _ ≤ max u.fieldSpace (9*d+3) at space
    rwa [frame.2.2.2.1] at space

end ANTLocal.Ch20.FastFactor
end
