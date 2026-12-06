/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentLayout
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

abbrev commitPlan : List BankPair := [(782,787),(18,788)]

/-- Move the completed merged pair back to the two persistent current rows.
The two fixed single-step rows survive unchanged. -/
theorem commit_segment_run {F : Type*} [Field F] (P : Program)
    (e src p h : ℕ) (f : F[X]) (one cur : F[X] × F[X]) (s : State F)
    (r : SegmentResult s e f cur.2) (L : SegmentLayout s src p h)
    (fits : f.natDegree ≤ h*h) (high : 9*f.natDegree+3 ≤ p)
    (resultX : ∀ j < f.natDegree, s.fields (p+h*h+j)=cur.1.coeff j)
    (seedX : ∀ j < f.natDegree, s.fields (p+4*(h*h)+j)=one.1.coeff j)
    (seedY : ∀ j < f.natDegree, s.fields (p+5*(h*h)+j)=one.2.coeff j)
    (padX : ∀ j, f.natDegree ≤ j → j < h*h → s.fields (p+j)=0)
    (padY : ∀ j, f.natDegree ≤ j → j < h*h → s.fields (p+2*(h*h)+j)=0)
    (loc : Placed P e (bankPlanCode e commitPlan)) :
    ∃ ticks z, DetPath P s z ticks ∧ SegmentBase z (e+18) f ∧
      SegmentRows z p f.natDegree (h*h) one cur ∧
      (∀ i, p+8*(h*h) ≤ i → z.fields i=s.fields i) ∧
      (∀ i, i < p → z.fields i=s.fields i) ∧
      (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) := by
  let d := f.natDegree
  let w := h*h
  change d ≤ w at fits; change 9*d+3 ≤ p at high
  have ok : ValidBankPlan s.naturals d commitPlan := by
    intro ab hab
    simp [commitPlan] at hab
    rcases hab with h|h <;> subst ab
    all_goals refine ⟨by decide,by decide,?_⟩
    all_goals simp only [L.archive,L.cur₁,L.cur₂,r.ctrl.accumulator]
    all_goals dsimp only [d,w] at *; omega
  obtain ⟨n,z,path,pc,go,regs,mem,fee,space⟩ := bank_plan_run P e d s.naturals commitPlan s loc
    r.pc r.live (fun _ _ => rfl) r.ctrl.width r.zero r.one ok
  have eq : z.fields = copiedCells (3*d+1) (p+7*w) d
      (copiedCells (p+w) (p+6*w) d s.fields) := by
    simpa only [commitPlan,copiedPlan,L.archive,L.cur₁,L.cur₂,r.ctrl.accumulator] using mem
  have before (i) (hi : i < p+6*w) : z.fields i=s.fields i := by
    rw [eq,copiedCells_skip _ _ _ _ _ (.inl (by omega)),copiedCells_skip _ _ _ _ _ (.inl hi)]
  refine ⟨n,z,path,⟨pc,go,?_,(regs _ (by decide)).trans r.zero,
    (regs _ (by decide)).trans r.one,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,fun i hi => before i (by omega),?_,fee,?_⟩
  · constructor
    all_goals rw [regs _ (by decide)]
    all_goals first | exact r.ctrl.width | exact r.ctrl.accumulator | exact r.ctrl.work |
      exact r.ctrl.scratch | exact r.ctrl.generator | exact r.ctrl.product
  · intro j hj
    change j < d at hj
    exact (before j (by omega)).trans (r.modulus j hj)
  · intro j hj
    change j < 2*d at hj; change z.fields (6*d+1+j)=_
    exact (before _ (by omega)).trans (r.clear j hj)
  · intro j hj
    change j < d at hj; change z.fields (p+4*w+j)=_
    exact (before _ (by omega)).trans (seedX j hj)
  · intro j hj
    change j < d at hj; change z.fields (p+5*w+j)=_
    exact (before _ (by omega)).trans (seedY j hj)
  · intro j hj
    change j < d at hj; change z.fields (p+6*w+j)=_
    rw [eq,copiedCells_skip _ _ _ _ _ (.inl (by omega)),copiedCells_hit _ _ _ _ _ hj]
    exact resultX j hj
  · intro j hj
    change j < d at hj; change z.fields (p+7*w+j)=_
    rw [eq,copiedCells_hit _ _ _ _ _ hj,copiedCells_skip _ _ _ _ _ (.inl (by omega))]
    exact r.acc j hj
  · intro j lo hi
    change j < w at hi
    exact (before _ (by omega)).trans (padX j lo hi)
  · intro j lo hi
    change j < w at hi; change z.fields (p+2*w+j)=_
    exact (before _ (by omega)).trans (padY j lo hi)
  · intro i hi; change p+8*w ≤ i at hi
    rw [eq,copiedCells_skip _ _ _ _ _ (.inr (by omega)),copiedCells_skip _ _ _ _ _ (.inr (by omega))]
  · intro i hi
    apply regs; simp only [PreservedBankReg,moveSrc,moveDst,moveCount]; omega
  · simp only [commitPlan,bankPlanLimit,L.archive,L.cur₁,L.cur₂,r.ctrl.accumulator] at space
    dsimp only [d,w] at *; omega

end ANTLocal.Ch20.FastFactor
end
