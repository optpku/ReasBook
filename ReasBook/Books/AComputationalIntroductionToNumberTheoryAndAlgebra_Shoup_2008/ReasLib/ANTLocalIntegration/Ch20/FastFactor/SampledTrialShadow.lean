/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampledFastTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine ANTLocal.Ch20.Proposal.RIP

private def shadowProgram (P : Program) (e : ℕ) : Program := det (.jump e) :: P.drop 1

private theorem shadow_program_proj (P : Program) (e : ℕ) :
    RandomFieldRAM.deterministicCode (shadowProgram P e) =
      shadowTape (RandomFieldRAM.deterministicCode P) e := by
  simp [RandomFieldRAM.deterministicCode,shadowProgram,shadowTape,det,List.map_drop]

private theorem shadow_program_site (P : Program) (e : ℕ) (code : Program) (h : 0 < e)
    (loc : Placed P e code) : Placed (shadowProgram P e) e code := by
  intro i hi
  have pos : 0 < e+i := by omega
  obtain ⟨j,jEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [jEq]
  simpa only [shadowProgram,List.getElem?_cons_succ,List.getElem?_drop,show 1+j=e+i by omega]
    using (loc i hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The physical accelerated trial starts directly in a random sample state.
Its deterministic interval returns the original draw count unchanged. -/
theorem sampled_fast_trial_after_sample {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : Bool) (mode : if odd then 2 < ringChar F else ringChar F=2)
    (P : Program) (e ret W k n : ℕ) (g : F[X]) (a : Fin g.natDegree → F) (s : State F)
    (gm : g.Monic) (hk : 0 < k) (split : k < g.natDegree) (pos : 0 < e)
    (safe : PositiveTape (RandomFieldRAM.deterministicCode P))
    (loc : Placed P e (sampledFastTrialCode odd e ret))
    (pc : s.pc=e) (live : s.status=.running) (finite : FiniteMemory s)
    (ctl : AgendaControls s W k (Fintype.card F) 0 1) (width : s.naturals binaryWidthReg=fieldWidth F)
    (pr : TracePorts s g.natDegree) (mem : TraceMemory s g.natDegree g (ANTLocal.Ch18.boundedPolynomial a) 0) :
    ∃ ticks z, advance P ticks (PMF.pure (s,n))=PMF.pure (z,n) ∧
      FastTrialResult odd s z ret W k g a := by
  let R := shadowProgram P s.pc
  let raw := shadowTape (RandomFieldRAM.deterministicCode P) s.pc
  obtain ⟨N,natZero⟩ := finite.naturals
  let I := shadowInput s N
  let x : State F := {s with fieldOps:=0}
  have seed : FieldRAM.run raw I 1=x :=
    shadow_seed (RandomFieldRAM.deterministicCode P) s N live natZero finite.fields
  have site : Placed R e (sampledFastTrialCode odd e ret) := by
    dsimp only [R];rw [pc];exact shadow_program_site P e _ pos loc
  have ctlX : AgendaControls x W k (Fintype.card F) 0 1 :=
    ⟨ctl.stride,ctl.common,ctl.card,ctl.pool,ctl.total,ctl.done,ctl.sizes,ctl.zero,ctl.one⟩
  have portsX : TracePorts x g.natDegree := ⟨pr.width,pr.sample,pr.square,pr.trace,pr.one,pr.temp,pr.zero⟩
  have memX : TraceMemory x g.natDegree g (ANTLocal.Ch18.boundedPolynomial a) 0 :=
    ⟨mem.modulus,mem.sample,mem.trace,mem.workZero⟩
  obtain ⟨t,r⟩ := sampled_fast_trial_run odd mode R I 1 e ret W k g a x gm hk split site
    (by rw [show RandomFieldRAM.deterministicCode R=raw from shadow_program_proj ..];exact seed)
    pc live ctlX width portsX memX
  let y := FieldRAM.run raw I (1+t)
  rw [show RandomFieldRAM.deterministicCode R=raw from shadow_program_proj ..] at r
  change FastTrialResult odd x y ret W k g a at r
  have law := advance_of_shadow P s N n t safe (pc ▸ pos) live natZero finite.fields r.live
  refine ⟨t,withPriorCharge s.fieldOps y,law,?_⟩
  refine ⟨r.pc,r.live,r.leftMono,r.rightMono,r.product,r.leftDegree,r.rightDegree,r.leftCoefficients,
    r.rightCoefficients,?_,r.space,r.preservedFields,r.savedRegs,r.tags,r.zero,r.one⟩
  change y.fieldOps+s.fieldOps ≤ s.fieldOps+_
  have fee := r.charge
  change y.fieldOps ≤ 0+_ at fee
  omega

end ANTLocal.Ch20.FastFactor
end
