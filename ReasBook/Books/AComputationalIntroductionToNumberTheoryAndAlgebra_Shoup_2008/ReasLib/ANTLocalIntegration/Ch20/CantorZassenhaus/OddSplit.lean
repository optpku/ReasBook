/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddDrift
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddTape
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

noncomputable def oddValue (g : F[X]) (k : ℕ) (a : Fin g.natDegree → F) : F[X] :=
  (ANTLocal.Ch18.boundedPolynomial a)^oddExponent (Fintype.card F) k-1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem odd_tail [DecidableEq F] {f g : F[X]} {k n : ℕ} {before : State F}
    {done tail : List F[X]} {u : State F × ℕ} {a : Fin g.natDegree → F}
    (hchar : 2<ringChar F) (kpos : 0 < k)
    (agenda : FactorAgenda f k done (g::tail))
    (drawn : DrawnContext f g k n before done tail u a)
    (small : (ANTLocal.Ch18.boundedPolynomial a).natDegree < g.natDegree) :
    ∃ t z, continueCountedKernel oddTape t u=PMF.pure z ∧
      Checkpoint f k z.1 done (splitTodo g (oddValue g k a) tail) ∧
      z.2=n+g.natDegree ∧
      countedCost z≤countedCost (before,n)+oddRate k F*(g.natDegree : ℝ≥0∞)^2 := by
  classical
  let d := g.natDegree
  let W := blockWidth f
  let w := fieldWidth F
  let v := oddValue g k a
  let left := monicGCD v g
  let right := g/left
  have active : g ∈ done++g::tail := by simp
  have ⟨gm,dpos⟩ := agenda.positive g active
  have fits : d+1 ≤ W := agenda.width active
  have q3 : 3≤fieldCard F := by
    have limit := Fintype.one_lt_card (α:=F)
    have odd := FiniteField.odd_card_of_char_ne_two hchar.ne'
    change 3≤Fintype.card F; omega
  have possible (j : ℕ) (hj : j < 324) : oddTape[edfTrial+j]? =
      ((oddTrialCode edfTrial oddReplace)[j]?).map RandomFieldRAM.Instr.deterministic := by
    have h := oddTape_sites.trial j (by simpa only [deterministic,List.length_map,show (oddTrialCode edfTrial oddReplace).length=324 from rfl] using hj)
    simpa only [deterministic,List.getElem?_map,show det=RandomFieldRAM.Instr.deterministic from rfl] using h
  obtain ⟨t₁,mid,first,result⟩ := odd_trial_afterSample oddTape u.1 u.2 edfTrial
    oddReplace d (fieldCard F) k g (ANTLocal.Ch18.boundedPolynomial a) oddTape_positive (by decide)
    possible drawn.pc drawn.live drawn.memory drawn.ports drawn.mem drawn.controls.card drawn.controls.common gm rfl dpos small q3 kpos
  change TraceTrialResult u.1 mid oddReplace d (oddSteps (fieldCard F) k) g left at result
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
  have firstPath : continueCountedKernel oddTape t₁ u=PMF.pure (mid,u.2) := by
    rwa [←advance_pure_eq_continuation]
  have midMem : FiniteMemory mid := by
    apply FiniteMemory.countedAdvance oddTape t₁ (p := PMF.pure u) (z := (mid,u.2))
    · intro z hz
      have eq : z=u := by simpa using hz
      simpa only [eq] using drawn.memory
    · rw [show RIP.advance oddTape t₁ (PMF.pure u)=PMF.pure (mid,u.2) from first]
      simp
  have rightWidth : d+1-left.natDegree=right.natDegree+1 := by
    rw [show right.natDegree=d-left.natDegree from result.rightDegree]
    omega
  obtain ⟨out,commit,pc,live,uncharged,space,outControls,outPool,outGap,outWidth⟩ :=
    replace_run oddTape oddReplace edfHead W k (fieldCard F) w mid done tail g left right
      oddTape_sites.commit result.pc result.live controls pool gap width current result.leftDegree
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
      totalFieldOperations (before,n)+(141*k*Nat.size (fieldCard F))*d^2 := by
    have bound : traceTrialBudget d (oddSteps (fieldCard F) k)+d ≤ (141*k*Nat.size (fieldCard F))*d^2 := by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using trial_charge (fieldCard F) k d q3 kpos dpos
    have ops := result.charge
    rw [drawn.charge] at ops
    simp only [totalFieldOperations,uncharged,drawn.draws]
    omega
  refine ⟨t₁+replaceTicks d left.natDegree,(out,u.2),?_,next,drawn.draws,?_⟩
  · rw [continuation_add,firstPath,PMF.pure_bind]
    exact commit.counted u.2
  · unfold countedCost oddRate
    exact_mod_cast charge


end ANTLocal.Ch20.CantorZassenhaus
