/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.DrawContext
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Tape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Merged
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitDrift
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TrialBudget

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.EDFAccounting ANTLocal.Ch20.EqualDegreeOutput
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1500000 in
/-- Run the trace, GCD, exact quotient, and pool commit on the same tape.
The commit returns to the head with either the old block or both proper
factors and consumes no more random draws. -/
theorem split_tail [DecidableEq F] {f g : F[X]} {k n : ℕ} {before : State F}
    {done tail : List F[X]} {u : State F × ℕ} {a : Fin g.natDegree → F}
    (hchar : ringChar F=2) (kpos : 0 < k)
    (agenda : FactorAgenda f k done (g::tail))
    (drawn : DrawnContext f g k n before done tail u a)
    (small : (ANTLocal.Ch18.boundedPolynomial a).natDegree < g.natDegree) :
    ∃ t z, continueCountedKernel factorTape t u=PMF.pure z ∧
      Checkpoint f k z.1 done (splitTodo g (splitValue g k a) tail) ∧
      z.2=n+g.natDegree ∧
      countedCost z≤countedCost (before,n)+energyRate k F*(g.natDegree : ℝ≥0∞)^2 := by
  classical
  let d := g.natDegree
  let W := blockWidth f
  let w := fieldWidth F
  let v := splitValue g k a
  let left := monicGCD v g
  let right := g/left
  have active : g ∈ done++g::tail := by simp
  have ⟨gm,dpos⟩ := agenda.positive g active
  have fits : d+1 ≤ W := agenda.width active
  have wpos : 0 < w := (characteristicTwo_width hchar).1
  have possible (j : ℕ) (hj : j < 195) : factorTape[edfTrial+j]? =
      ((traceTrialCode edfTrial edfReplace)[j]?).map RandomFieldRAM.Instr.deterministic := by
    have h := factorTape_sites.trial j (by simpa only [deterministic,List.length_map,traceTrialCode_length] using hj)
    simpa only [deterministic,List.getElem?_map,show det=RandomFieldRAM.Instr.deterministic from rfl] using h
  obtain ⟨t₁,mid,first,result⟩ := traceTrial_afterSample hchar factorTape u.1 u.2 edfTrial
    edfReplace d w k g (ANTLocal.Ch18.boundedPolynomial a) factorTape_positive (by decide)
    possible drawn.pc drawn.live drawn.memory drawn.ports drawn.mem drawn.count gm rfl dpos small
  change TraceTrialResult u.1 mid edfReplace d (w*k) g left at result
  have dleft : left.natDegree≤d := by
    refine natDegree_le_of_dvd ⟨right,result.product.symm⟩ gm.ne_zero
  have pool : FactorPool mid W (done++g::tail) := by
    intro slot hslot
    refine (drawn.pool slot hslot).frame (result.nats _ (by dsimp [widthAddress]; omega)) ?_
    intro j _
    apply result.frame
    change 11*d+4 ≤ poolAddress W slot+j
    dsimp only [poolAddress]
    omega
  have gap : GapZero mid W := by
    intro j lo hi
    rw [result.frame _ (by omega)]
    exact drawn.gap j lo hi
  have controls : AgendaControls mid W k (fieldCard F) done.length (done++g::tail).length := by
    apply drawn.controls.transport
    intro r hr
    apply result.nats
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  have current := (result.nats currentWidthReg (by decide)).trans drawn.current
  have width := (result.nats binaryWidthReg (by decide)).trans drawn.width
  have firstPath : continueCountedKernel factorTape t₁ u=PMF.pure (mid,u.2) := by
    rwa [←advance_pure_eq_continuation]
  have midMem : FiniteMemory mid := by
    apply FiniteMemory.countedAdvance factorTape t₁ (p := PMF.pure u) (z := (mid,u.2))
    · intro z hz
      have eq : z=u := by simpa using hz
      simpa only [eq] using drawn.memory
    · rw [show RIP.advance factorTape t₁ (PMF.pure u)=PMF.pure (mid,u.2) from first]
      simp
  have rightWidth : d+1-left.natDegree=right.natDegree+1 := by
    rw [show right.natDegree=d-left.natDegree from result.rightDegree]
    omega
  obtain ⟨out,commit,pc,live,uncharged,space,outControls,outPool,outGap,outWidth⟩ :=
    replace_run factorTape edfReplace edfHead W k (fieldCard F) w mid done tail g left right
      factorTape_sites.commit result.pc result.live controls pool gap width current result.leftDegree
      dleft result.rightDegree (fun j hj => result.leftCoefficients j (by omega))
      (fun j hj => result.rightCoefficients j (by rwa [rightWidth]))
  have scratch : 11*d+4 ≤ 80*W := by omega
  have midSpace : mid.fieldSpace≤layoutBudget f :=
    result.space.trans (max_le drawn.space (scratch.trans (space_reserve (f:=f))))
  have reserve : (128+(done++g::tail).length+1)*W ≤ layoutBudget f := by
    have slots := agenda.slotCount
    have nonzero : 0 < f.natDegree := by dsimp [W,blockWidth] at fits; omega
    rw [layoutBudget,pow_two,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    dsimp [W,blockWidth]
    omega
  have next : Checkpoint f k out done (splitTodo g v tail) := by
    change Checkpoint f k out done (replaceTodo g left right tail)
    refine ⟨pc,live,outControls,outPool,?_,outGap,outWidth,finite_after_path commit midMem,
      space.trans (max_le midSpace reserve)⟩
    exact splitTodo_agenda agenda v
  have charge : totalFieldOperations (out,u.2) ≤
      totalFieldOperations (before,n)+(64*k*Nat.size (fieldCard F))*d^2 := by
    have bitsPos : 0 < Nat.size (fieldCard F) := wpos.trans_le (Nat.sub_le _ _)
    have bound : traceTrialBudget d (w*k)+d ≤ (64*k*Nat.size (fieldCard F))*d^2 := by
      simpa only [traceTrialBudget] using trialBudget_le d k (Nat.size (fieldCard F)) dpos kpos bitsPos
    have ops := result.charge
    rw [drawn.charge] at ops
    simp only [totalFieldOperations,uncharged,drawn.draws]
    omega
  refine ⟨t₁+replaceTicks d left.natDegree,(out,u.2),?_,next,drawn.draws,?_⟩
  · rw [continuation_add,firstPath,PMF.pure_bind]
    exact commit.counted u.2
  · unfold countedCost energyRate
    exact_mod_cast charge

end ANTLocal.Ch20.EDFMachine
end
