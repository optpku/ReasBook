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

set_option maxRecDepth 8192 in
/-- Fetch both independent source segments from their persistent banks, rebuild
the unit accumulator and prepare the five padded work banks for one merge. -/
theorem stage_segment_run {F : Type*} [Field F] (P : Program)
    (e src p h rx ry : ℕ) (f : F[X]) (l r : F[X] × F[X]) (s : State F)
    (base : SegmentBase s e f) (layout : SegmentLayout s src p h)
    (hd : 0 < f.natDegree) (fits : f.natDegree ≤ h*h)
    (high : 9*f.natDegree+3 ≤ p)
    (rrx : s.naturals 791=rx) (rry : s.naturals 792=ry)
    (bx : p+4*(h*h) ≤ rx ∧ rx+f.natDegree ≤ p+8*(h*h))
    (by_ : p+4*(h*h) ≤ ry ∧ ry+f.natDegree ≤ p+8*(h*h))
    (lx : ∀ j < f.natDegree, s.fields (p+6*(h*h)+j)=l.1.coeff j)
    (ly : ∀ j < f.natDegree, s.fields (p+7*(h*h)+j)=l.2.coeff j)
    (r₁ : ∀ j < f.natDegree, s.fields (rx+j)=r.1.coeff j)
    (r₂ : ∀ j < f.natDegree, s.fields (ry+j)=r.2.coeff j)
    (sm₁ : r.1.natDegree < f.natDegree) (sm₂ : r.2.natDegree < f.natDegree)
    (padX : ∀ j, f.natDegree ≤ j → j < h*h → s.fields (p+j)=0)
    (padY : ∀ j, f.natDegree ≤ j → j < h*h → s.fields (p+2*(h*h)+j)=0)
    (loc : Placed P e (stageSegmentCode e)) :
    ∃ ticks z, DetPath P s z ticks ∧ BabyAt z (e+53) src h f l.1 1 ∧
      ComposeArgs z src p (p+8*(h*h)) h h ∧
      (∀ j < h*h, z.fields (p+j)=r.1.coeff j) ∧
      (∀ j < h*h, z.fields (p+2*(h*h)+j)=r.2.coeff j) ∧
      (∀ j < f.natDegree, z.fields (p+3*(h*h)+j)=l.2.coeff j) ∧
      (∀ i, p+4*(h*h) ≤ i → z.fields i=s.fields i) ∧
      (∀ i, 9*f.natDegree+3 ≤ i → i<p → z.fields i=s.fields i) ∧
      (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) := by
  let d := f.natDegree
  let w := h*h
  change 0 < d at hd; change d ≤ w at fits; change 9*d+3 ≤ p at high
  change p+4*w ≤ rx ∧ rx+d ≤ p+8*w at bx
  change p+4*w ≤ ry ∧ ry+d ≤ p+8*w at by_
  obtain ⟨moves,rest⟩ := placed_append loc
  obtain ⟨unit,ports⟩ := placed_append rest
  have ok : ValidBankPlan s.naturals d stagePlan := by
    intro ab hab
    simp [stagePlan] at hab
    rcases hab with h|h|h|h|h <;> subst ab
    all_goals refine ⟨by decide,by decide,?_⟩
    all_goals simp only [base.ctrl.width,base.ctrl.generator,base.ctrl.accumulator,base.ctrl.product,
      layout.cur₁,layout.cur₂,layout.work₁,layout.work₂,layout.keepLeft,rrx,rry]
    all_goals dsimp only [d,w] at *; omega
  obtain ⟨n,u,run,pcU,goU,regs,values,feeU,spaceU⟩ := bank_plan_run P e d s.naturals stagePlan s
    moves base.pc base.live (fun _ _ => rfl) base.ctrl.width base.zero base.one ok
  have pcU' : u.pc=e+45 := pcU
  have ptr : u.naturals 18=3*d+1 := (regs _ (by decide)).trans base.ctrl.accumulator
  let v := FieldRAM.nextField u (3*d+1) (1:F) [] 0
  have f45 : P[e+45]?=some (det (.fieldConst 18 1)) := unit 0 (by simp)
  have op : DetPath P u v 1 := by
    apply DetPath.one (by simpa only [pcU'] using f45)
    simp [FieldRAM.step,pcU',goU,det_fetch f45,ptr,v]
  let z := controlState stagePorts v
  have sv : v.pc=e+46 := by change u.pc+1=_; omega
  have set : DetPath P v z 7 := control_run P (e+46) stagePorts v ports sv goU
  have old (i) (safe : PreservedBankReg i ∧ i ≠ powerSlot ∧ i ≠ powerLeft ∧ i ≠ hornerTable ∧
      i ≠ hornerCoeffs ∧ i ≠ hornerTemp ∧ i ≠ hornerWidth ∧ i ≠ hornerLeft) : z.naturals i=s.naturals i := by
    simp [z,stagePorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,safe.2.1,safe.2.2.1,safe.2.2.2.1,safe.2.2.2.2.1,safe.2.2.2.2.2.1,
      safe.2.2.2.2.2.2.1,safe.2.2.2.2.2.2.2]
    exact regs i safe.1
  have vv (i) (hi : i ≠ 3*d+1) : z.fields i=u.fields i := Function.update_of_ne hi _ _
  have low (i) (hi : i < d) : z.fields i=s.fields i := by
    rw [vv i (by omega),values]
    simp only [stagePlan,copiedPlan,base.ctrl.generator,base.ctrl.accumulator,base.ctrl.product,
      layout.cur₁,layout.cur₂,layout.work₁,layout.work₂,layout.keepLeft,rrx,rry]
    change copiedCells (6*d+1) (3*d+1) d _ i=_
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
  have outside (i) (hi : p+4*w ≤ i) : z.fields i=s.fields i := by
    rw [vv i (by omega),values]
    simp only [stagePlan,copiedPlan,base.ctrl.generator,base.ctrl.accumulator,base.ctrl.product,
      layout.cur₁,layout.cur₂,layout.work₁,layout.work₂,layout.keepLeft,rrx,rry]
    dsimp only [d,w] at *
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
  have eqMem : u.fields = copiedCells (6*d+1) (3*d+1) d
      (copiedCells (p+7*w) (p+3*w) d (copiedCells ry (p+2*w) d
        (copiedCells rx p d (copiedCells (p+6*w) (d+1) d s.fields)))) := by
    simpa only [stagePlan,copiedPlan,base.ctrl.generator,base.ctrl.accumulator,base.ctrl.product,
      layout.cur₁,layout.cur₂,layout.work₁,layout.work₂,layout.keepLeft,rrx,rry] using values
  have pcZ : z.pc=e+53 := by
    simp [z,stagePorts,controlState,NatCommand.apply,sv,Nat.add_assoc]
  have zV (i) (good : PreservedBankReg i) : v.naturals i=s.naturals i := regs i good
  have prepArgs : z.naturals powerSlot=src ∧ z.naturals powerLeft=h ∧
      ComposeArgs z src p (p+8*w) h h := by
    refine ⟨?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
    all_goals simp [z,stagePorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      zV 780 (by decide),zV 790 (by decide),zV 781 (by decide),zV 789 (by decide),zV ctlZero (by decide),base.zero,layout.table,layout.width,layout.work₁,layout.temp,w]
  refine ⟨_,z,run.trans (op.trans set),?_,prepArgs.2.2,?_,?_,?_,outside,?_,?_,?_,?_⟩
  · refine ⟨pcZ,goU,?_,prepArgs.1,prepArgs.2.1,(old _ (by decide)).trans base.zero,
      (old _ (by decide)).trans base.one,?_,?_,fun i hi => (low i hi).trans (base.modulus i hi),?_⟩
    · constructor
      all_goals rw [old _ (by decide)]
      all_goals first | exact base.ctrl.width | exact base.ctrl.accumulator | exact base.ctrl.work |
        exact base.ctrl.scratch | exact base.ctrl.generator | exact base.ctrl.product
    · intro j hj
      change j < d at hj
      by_cases hz : j=0
      · subst j; change Function.update u.fields (3*d+1) (1:F) (3*d+1) = _
        simp
      · change z.fields (3*d+1+j)=_
        rw [vv _ (by omega),eqMem,copiedCells_hit _ _ _ _ _ hj]
        repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
        rw [base.clear j (by change j < 2*d; omega)]
        change 0=(1:F[X]).coeff j; simp [Polynomial.coeff_one,hz]
    · intro j hj
      change j < d at hj; change z.fields (d+1+j)=_
      rw [vv _ (by omega),eqMem]
      repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
      exact (copiedCells_hit _ _ _ _ _ hj).trans (lx j hj)
    · intro j hj
      change j < 2*d at hj; change z.fields (6*d+1+j)=_
      rw [vv _ (by omega),eqMem]
      repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
      exact base.clear j hj
  · intro j hj
    change j < w at hj
    rw [vv _ (by omega),eqMem]
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
    by_cases jd : j < d
    · rw [copiedCells_hit _ _ _ _ _ jd,copiedCells_skip _ _ _ _ _ (by omega)]
      exact r₁ j jd
    · rw [copiedCells_skip _ _ _ _ _ (by omega),copiedCells_skip _ _ _ _ _ (by omega),
        padX j (by omega) hj,coeff_eq_zero_of_natDegree_lt (by change r.1.natDegree < d at sm₁; omega)]
  · intro j hj
    change j < w at hj; change z.fields (p+2*w+j)=_
    rw [vv _ (by omega),eqMem]
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
    by_cases jd : j < d
    · rw [copiedCells_hit _ _ _ _ _ jd]
      repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
      exact r₂ j jd
    · rw [copiedCells_skip _ _ _ _ _ (by omega)]
      repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
      rw [padY j (by omega) hj,coeff_eq_zero_of_natDegree_lt (by change r.2.natDegree < d at sm₂; omega)]
  · intro j hj
    change j < d at hj; change z.fields (p+3*w+j)=_
    rw [vv _ (by omega),eqMem,copiedCells_skip _ _ _ _ _ (by omega),copiedCells_hit _ _ _ _ _ hj]
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
    exact ly j hj
  · intro i hi lt
    change 9*d+3 ≤ i at hi
    rw [vv _ (by omega),eqMem]
    repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
  · intro i hi
    apply old
    simp only [PreservedBankReg,moveSrc,moveDst,moveCount,powerSlot,powerLeft,hornerTable,
      hornerCoeffs,hornerTemp,hornerWidth,hornerLeft]; omega
  · exact feeU
  · change max u.fieldSpace (3*d+1+1) ≤ _
    simp only [stagePlan,bankPlanLimit,base.ctrl.generator,base.ctrl.accumulator,base.ctrl.product,
      layout.cur₁,layout.cur₂,layout.work₁,layout.work₂,layout.keepLeft,rrx,rry] at spaceU
    dsimp only [d,w] at *; omega

end ANTLocal.Ch20.FastFactor
end
