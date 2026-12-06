/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.EDFMachine

/-- Execute the odd Euler split with no further draws following the uniform sample. -/
theorem odd_trial_afterSample {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : RandomFieldRAM.Program) (s : FieldRAM.State F)
    (draws entry ret d q k : ℕ) (f a : F[X])
    (safe : PositiveTape (RandomFieldRAM.deterministicCode code))
    (entryPos : 0 < entry)
    (fetch : ∀ j < 324, code[entry+j]? = ((oddTrialCode entry ret)[j]?).map RandomFieldRAM.Instr.deterministic)
    (pc : s.pc=entry) (live : s.status=.running) (memory : FiniteMemory s)
    (ports : TracePorts s d) (mem : TraceMemory s d f a 0)
    (rq : s.naturals 202=q) (rk : s.naturals 201=k)
    (mono : f.Monic) (degree : f.natDegree=d) (hd : 0 < d) (small : a.natDegree < d) (q3 : 3≤q) (hk : 0<k) :
    let h := monicGCD (a^oddExponent q k-1) f
    ∃ fuel z, advance code fuel (PMF.pure (s,draws))=PMF.pure (z,draws) ∧
      TraceTrialResult s z ret d (oddSteps q k) f h := by
  let det := RandomFieldRAM.deterministicCode code
  let tape := shadowTape det s.pc
  obtain ⟨N,natZero⟩ := memory.naturals
  let inp := shadowInput s N
  have seed : run tape inp 1={s with fieldOps:=0} :=
    shadow_seed det s N live natZero memory.fields
  have get : ∀ j < 324, tape[entry+j]?=(oddTrialCode entry ret)[j]? := by
    intro j hj
    rw [show tape[entry+j]?=det[entry+j]? from shadowTape_fetch det s.pc _ (by omega)]
    simp only [det,RandomFieldRAM.deterministicCode,List.getElem?_map,fetch j hj,Option.map_map]
    cases (oddTrialCode entry ret)[j]? <;> rfl
  obtain ⟨fuel,out⟩ := odd_trial_run tape inp 1 entry ret d q k f a get
    (by rw [seed]; exact pc) (by rw [seed]; exact live)
    (by rw [seed]; exact rq) (by rw [seed]; exact rk)
    (by rw [seed]; exact ⟨ports.width,ports.sample,ports.square,ports.trace,ports.one,ports.temp,ports.zero⟩)
    (by rw [seed]; exact ⟨mem.modulus,mem.sample,mem.trace,mem.workZero⟩)
    mono degree hd small q3 hk
  let z := run tape inp (1+fuel)
  have eq := advance_of_shadow code s N draws fuel safe (by rw [pc]; exact entryPos) live natZero memory.fields out.live
  refine ⟨fuel,withPriorCharge s.fieldOps z,eq,?_⟩
  refine ⟨out.pc,out.live,out.leftMono,out.rightMono,out.product,out.leftDegree,out.rightDegree,
    out.leftCoefficients,out.rightCoefficients,?_,?_,?_,?_⟩
  · have bound := out.charge
    rw [seed] at bound
    change z.fieldOps ≤ 0+traceTrialBudget d (oddSteps q k) at bound
    change z.fieldOps+s.fieldOps ≤ s.fieldOps+traceTrialBudget d (oddSteps q k)
    omega
  · have b := out.space
    rw [seed] at b
    exact b
  · intro r hr
    have eq := out.nats r hr
    rw [seed] at eq
    exact eq
  · intro i hi
    have eq := out.frame i hi
    rw [seed] at eq
    exact eq

end ANTLocal.Ch20.CantorZassenhaus
