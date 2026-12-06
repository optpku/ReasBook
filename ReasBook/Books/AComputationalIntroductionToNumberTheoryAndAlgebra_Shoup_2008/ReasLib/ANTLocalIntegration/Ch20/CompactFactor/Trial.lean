/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Draw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.AfterTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddSplit
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TrialBudget
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine Berlekamp.B2Machine EqualDegreeOutput CantorZassenhaus
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal
variable {F : Type*} [Field F] [Fintype F]

def validMode (odd : Bool) (F : Type*) [Field F] := if odd then 2 < ringChar F else ringChar F=2

noncomputable def value (odd : Bool) (g : F[X]) (k : ℕ) (a : Fin g.natDegree → F) :=
  if odd then oddValue g k a else splitValue g k a

def rate (odd : Bool) (k q : ℕ) := (if odd then 141 else 64)*k*Nat.size q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem call_kernel [DecidableEq F] (odd : Bool) (ok : validMode odd F)
    (f g : F[X]) (k n : ℕ) (s : State F) (done tail : List F[X]) (u : State F × ℕ) (a : Fin g.natDegree → F)
    (h : Sampled f g k n s done tail u a) (hk : 0 < k) :
    let d := g.natDegree
    let q := Fintype.card F
    let steps := if odd then oddSteps q k else fieldWidth F*k
    let left := monicGCD (value odd g k a) g
    ∃ fuel z, RIP.advance (tape odd) fuel (PMF.pure u)=PMF.pure (z,u.2) ∧
      TraceTrialResult u.1 z splitPC d steps g left ∧
      traceTrialBudget d steps+d ≤ rate odd k q * d^2 := by
  dsimp only
  have proper := h.resident.agenda.positive g (by simp)
  have small := degree_sample g.natDegree a proper.2
  cases odd with
  | false =>
    have place := (placed_append (show Placed (tape false) trialPC
      (deterministic (traceTrialCode trialPC splitPC) ++ List.replicate 129 (det (.jump splitPC))) from (sites false).tryPart)).1
    have fetch (i : ℕ) (hi : i < 195) : (tape false)[trialPC+i]?=
        ((traceTrialCode trialPC splitPC)[i]?).map RandomFieldRAM.Instr.deterministic := by
      simpa only [deterministic,List.getElem?_map,show det=RandomFieldRAM.Instr.deterministic from rfl] using
        place i (by simpa only [deterministic,List.length_map,traceTrialCode_length] using hi)
    obtain ⟨t,z,run,res⟩ := traceTrial_afterSample ok (tape false) u.1 u.2 trialPC splitPC g.natDegree
      (fieldWidth F) k g (ANTLocal.Ch18.boundedPolynomial a) (positive_tape false) (by decide) fetch h.pc
      h.resident.live h.resident.memory h.ports h.mem h.count proper.1 rfl proper.2 small
    refine ⟨t,z,run,res,?_⟩
    simpa [traceTrialBudget,rate,fieldWidth] using (trialBudget_le g.natDegree k (Fintype.card F).size proper.2 hk (Nat.size_pos.mpr Fintype.card_pos))
  | true =>
    have three : 3 ≤ Fintype.card F := by
      have large := Fintype.one_lt_card (α:=F)
      have parity := FiniteField.odd_card_of_char_ne_two (show 2<ringChar F from ok).ne'
      omega
    have fetch (i : ℕ) (hi : i < 324) : (tape true)[trialPC+i]?=
        ((oddTrialCode trialPC splitPC)[i]?).map RandomFieldRAM.Instr.deterministic := by
      have site : Placed (tape true) trialPC (deterministic (oddTrialCode trialPC splitPC)) := (sites true).tryPart
      simpa only [deterministic,List.getElem?_map,show det=RandomFieldRAM.Instr.deterministic from rfl] using
        site i (by simpa only [deterministic,List.length_map,show (oddTrialCode trialPC splitPC).length=324 from rfl] using hi)
    obtain ⟨t,z,run,res⟩ := odd_trial_afterSample (tape true) u.1 u.2 trialPC splitPC g.natDegree
      (Fintype.card F) k g (ANTLocal.Ch18.boundedPolynomial a) (positive_tape true) (by decide) fetch h.pc
      h.resident.live h.resident.memory h.ports h.mem h.resident.controls.card h.resident.controls.common
      proper.1 rfl proper.2 small three hk
    refine ⟨t,z,run,res,?_⟩
    simpa [rate,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (trial_charge (Fintype.card F) k g.natDegree three hk proper.2)

theorem trial [DecidableEq F] (odd : Bool) (ok : validMode odd F) (f g : F[X]) (k n : ℕ)
    (s : State F) (done tail : List F[X]) (u : State F × ℕ) (a : Fin g.natDegree → F)
    (h : Sampled f g k n s done tail u a) (hk : 0 < k) :
    let v := value odd g k a
    let left := monicGCD v g
    let right := g/left
    ∃ t z, continueCountedKernel (tape odd) t u=PMF.pure z ∧
      Active f k z.1 done (newTodo g left right tail) ∧ z.2=n+g.natDegree ∧
      countedCost z ≤ countedCost (s,n)+(rate odd k (Fintype.card F) : ℝ≥0∞)*(g.natDegree : ℝ≥0∞)^2 := by
  classical
  let v := value odd g k a
  let left := monicGCD v g
  let right := g/left
  let steps := if odd then oddSteps (Fintype.card F) k else fieldWidth F*k
  obtain ⟨t,mid,run,res,budget⟩ := call_kernel odd ok f g k n s done tail u a h hk
  change TraceTrialResult u.1 mid splitPC g.natDegree steps g left at res
  have tapeRun : continueCountedKernel (tape odd) t u=PMF.pure (mid,u.2) := by rwa [←advance_pure_eq_continuation]
  have mem : FiniteMemory mid := by
    apply FiniteMemory.countedAdvance (tape odd) t (p:=PMF.pure u) (z:=(mid,u.2))
    · intro z hz
      obtain rfl : z=u := by simpa using hz
      exact h.resident.memory
    · rw [run];simp
  have bounds := low_scratch h.resident.agenda
  have ctx : Active f k mid done (g::tail) splitPC :=
    transport h.resident res.pc res.live (by
        intro i hi
        apply res.nats
        simp [protectedRegs,strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
          slotAdr,stopAdr,leafCount,binaryWidthReg] at hi
        omega)
      (fun i => res.nats _ (by dsimp [tagAddress];omega))
      (fun i hi => res.frame i (by omega)) mem
      (res.space.trans (max_le h.resident.space (by dsimp [cap];omega)))
  have width := (res.nats currentWidthReg (by decide)).trans h.width
  have sum : left.natDegree+right.natDegree=g.natDegree := by rw [← natDegree_mul res.leftMono.ne_zero res.rightMono.ne_zero,res.product]
  obtain ⟨m,z,tailRun,active,fee⟩ := next_agenda odd f g left right k done tail mid ctx width res.leftDegree
    res.leftMono res.rightMono res.product (fun i hi => res.leftCoefficients _ (by omega))
    (fun i hi => res.rightCoefficients _ (by omega))
  refine ⟨t+m,(z,u.2),?_,active,h.draws,?_⟩
  · rw [continuation_add,tapeRun,PMF.pure_bind];exact tailRun.counted u.2
  · have charge := res.charge
    rw [h.field] at charge
    change traceTrialBudget g.natDegree steps+g.natDegree ≤ _ at budget
    have raw : totalFieldOperations (z,u.2) ≤ totalFieldOperations (s,n)+rate odd k (Fintype.card F)*g.natDegree^2 := by
      simp only [totalFieldOperations,fee,h.draws];omega
    exact_mod_cast raw

end ANTLocal.Ch20.CompactFactor
end
