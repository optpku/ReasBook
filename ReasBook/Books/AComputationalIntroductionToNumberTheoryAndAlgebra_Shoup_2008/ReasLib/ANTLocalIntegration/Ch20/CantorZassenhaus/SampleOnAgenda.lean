/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddTape
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

theorem sample_on_agenda (P : Program) (finish : ℕ)
    (dispatch : Placed P edfHead (dispatchCode edfHead finish edfPrepare))
    (prepare : Placed P edfPrepare (prepareCode edfPrepare))
    (draw : Placed P edfDraw (drawWindowCode edfDraw edfTrial)) {f g : F[X]} {k n : ℕ} {s : State F} {done tail : List F[X]}
    (h : Checkpoint f k s done (g::tail)) (large : k < g.natDegree) :
    ∃ (ticks : ℕ) (sample : (Fin g.natDegree → F) → State F × ℕ), 0 < ticks ∧
      continueCountedKernel P ticks (s,n)=
        (PMF.uniformOfFintype (Fin g.natDegree → F)).map sample ∧
      ∀ a, DrawnContext f g k n s done tail (sample a) a := by
  let W := blockWidth f
  let d := g.natDegree
  let total := (done++g::tail).length
  have current : done.length < total := by simp [total]
  have slot : FactorSlot s W done.length g := by simpa using h.pool done.length current
  let chosen := chosenState s edfHead
  obtain ⟨pick,pc,live,selected,limit,regs,fields,noCharge,extent⟩ :=
    dispatch_pick P edfHead finish edfPrepare W k (fieldCard F) done.length total
      s g dispatch h.pc h.live current h.controls slot
  have choosesSplit : chosen.naturals currentWidthReg ≠ chosen.naturals widthLimitReg := by
    rw [selected.width,limit]
    omega
  let prep : State F := {chosen with pc:=edfPrepare}
  have enter := dispatch_split P edfHead finish edfPrepare chosen
    dispatch pc live choosesSplit
  have hReg : AgendaControls prep W k (fieldCard F) done.length total :=
    chosen_keeps_controls h.controls regs
  have hSlot : FactorSlot prep W done.length g :=
    slot.frame (chosen_keeps_meta regs done.length) (fun _ _ => congrFun fields _)
  have hGap : GapZero prep W := fun i lo hi => (congrFun fields i).trans (h.gap i lo hi)
  have w : prep.naturals binaryWidthReg=fieldWidth F :=
    (regs _ (by decide) (by decide) (by decide) (by decide)).trans h.fieldWidth
  obtain ⟨before,work,prepared⟩ :=
    prepare_run P edfPrepare W k (fieldCard F) done.length total (fieldWidth F)
      prep g prepare rfl live hReg w ⟨selected.address,selected.width⟩ hSlot hGap
  have ran := pick.trans (enter.trans work)
  let ticks := 6+(1+preparationTicks d)
  let samp (a : Fin d → F) := (drawnWindow before edfDraw edfTrial (d+1) a,n+d)
  have law := drawWindowCode_law P before edfDraw edfTrial (d+1) d n
    prepared.pc prepared.running prepared.drawBase prepared.drawZero prepared.drawLimit
    (fun j hj => draw j hj)
  have sampled : continueCountedKernel P (ticks+(4*d+3)) (s,n)=
      (PMF.uniformOfFintype (Fin d → F)).map samp := by
    rw [continuation_add,ran.counted,PMF.pure_bind,←advance_pure_eq_continuation]
    exact law
  refine ⟨ticks+(4*d+3),samp,by omega,sampled,?_⟩
  intro a
  let t := (samp a).1
  obtain ⟨newCells,elseCells⟩ := drawnWindow_cells before edfDraw edfTrial (d+1) a
  obtain ⟨tPC,tLive,tOps,tSpace,tRegs⟩ := drawnWindow_controls before edfDraw edfTrial (d+1) a
  have keep (r : ℕ) (h₁ : 132 ≤ r) (h₂ : r ≠ moveSrc) (h₃ : r ≠ moveDst) (h₄ : r ≠ moveCount) :
      t.naturals r=prep.naturals r := (tRegs r (by omega) (by omega)).trans (prepared.regs r h₁ h₂ h₃ h₄)
  have exterior (i : ℕ) (hi : 12*d+4 ≤ i) : t.fields i=s.fields i :=
    (elseCells i (.inr (by omega))).trans ((prepared.external i hi).trans (congrFun fields i))
  have fit := slot.span
  have maxPool := space_at_most h.agenda
  have extentPrep : before.fieldSpace ≤ layoutBudget f := by
    apply prepared.space.trans
    rw [hReg.done]
    refine max_le (extent.trans_le h.space) (max_le ?_ space_reserve)
    exact (poolAddress_space current fit).trans maxPool
  have extentDraw : t.fieldSpace ≤ layoutBudget f := by
    rw [tSpace]
    unfold drawWindowPeak
    split
    · exact extentPrep
    · refine max_le extentPrep ?_
      exact (show d+1+d ≤ 80*W by omega).trans space_reserve
  have physical : TraceMemory t d g (ANTLocal.Ch18.boundedPolynomial a) 0 := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact (elseCells i (.inl hi)).trans (prepared.coefficients i hi)
    · intro i hi
      exact (newCells ⟨i,hi⟩).trans (coeff_sample d a i hi).symm
    · intro i hi
      rw [elseCells _ (.inr (by omega)),prepared.cleared _ (by omega) (by omega),coeff_zero]
    · intro i hi
      rw [elseCells _ (.inr (by omega)),prepared.cleared _ (by omega) (by omega)]
  refine ⟨tPC,tLive.trans prepared.running,rfl,tOps.trans (prepared.charge.trans noCharge),
    extentDraw,prepared.ports.congr ?_,physical,?_,hReg.transport ?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact tRegs r (by simp at hr;omega) (by simp at hr;omega)
  · exact (tRegs _ (by decide) (by decide)).trans prepared.traceCount
  · intro r hr
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    apply keep r <;> (try dsimp only [moveSrc,moveDst,moveCount]); all_goals omega
  · intro i hi
    refine (h.pool i hi).frame ?_ ?_
    · have frame := keep (widthAddress i)
      refine (frame ?_ ?_ ?_ ?_).trans (chosen_keeps_meta regs i) <;>
        (dsimp only [widthAddress,moveSrc,moveDst,moveCount]; omega)
    · intro j _
      exact exterior _ (by change 12*d+4 ≤ 128*W+i*W+j;omega)
  · intro i lo hi
    rw [exterior _ (by omega)]
    exact h.gap i lo hi
  · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans w
  · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans selected.width
  · have hb : FiniteMemory before := finite_after_path ran h.memory
    apply FiniteMemory.countedAdvance P (4*d+3) (p:=PMF.pure (before,n))
    · intro u hu
      simp only [PMF.support_pure,Set.mem_singleton_iff] at hu
      exact hu.symm ▸ hb
    · rw [law,PMF.support_map]
      exact ⟨a,by simp,rfl⟩


end ANTLocal.Ch20.CantorZassenhaus
