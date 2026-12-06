/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentStage
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentCommit
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

def cycleSelect (seed : Bool) : List NatCommand :=
  [.copy 791 (if seed then 785 else 787),.copy 792 (if seed then 786 else 788)]

def cycleLength (k : SegmentKind) : ℕ := match k with | .trace => 392 | .norm => 457
def segmentCycleCode (k : SegmentKind) (seed : Bool) (e : ℕ) : Program :=
  controlCode (cycleSelect seed) ++ (stageSegmentCode (e+2) ++
    (segmentMergeCode k (e+55) ++ bankPlanCode (e+55+(segmentMergeCode k (e+55)).length) commitPlan))

set_option maxRecDepth 8192 in
theorem segmentCycle_length (k : SegmentKind) (b : Bool) (e : ℕ) :
    (segmentCycleCode k b e).length = cycleLength k := by cases k <;> rfl

def cycleFee (k : SegmentKind) (d h : ℕ) : ℕ :=
  4*d*d*h+2*(h*(4*d*d+2*d*h))+segmentJoinFee k d

structure SegmentLoopAt {F : Type*} [Field F] (s : State F) (e src p h : ℕ) (f : F[X])
    (one cur : F[X] × F[X]) : Prop where
  base : SegmentBase s e f
  layout : SegmentLayout s src p h
  rows : SegmentRows s p f.natDegree (h*h) one cur

set_option maxRecDepth 8192 in
theorem segment_cycle_run {F : Type*} [Field F] [Fintype F] (k : SegmentKind) (seed : Bool)
    (P : Program) (I : FieldRAM.Input F) (t e src p h n : ℕ) (f : F[X])
    (a : AdjoinRoot f) (one cur : F[X] × F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : SegmentLoopAt s e src p h f one cur)
    (h1 : k.Represents f a 1 one) (hn : k.Represents f a n cur)
    (loc : Placed P e (segmentCycleCode k seed e)) :
    let next := k.merge f cur (if seed then one else cur)
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentLoopAt z (e+cycleLength k) src p h f one next ∧
             k.Represents f a (n+(if seed then 1 else n)) next ∧
             (∀ i, p+8*(h*h) < i → z.fields i=s.fields i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i<src → z.fields i=s.fields i) ∧
             (∀ i, 753 < i → i ≠ 791 → i ≠ 792 → z.naturals i=s.naturals i) ∧
             z.fieldOps=s.fieldOps+cycleFee k f.natDegree h ∧
             z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)+1) := by
  let d := f.natDegree
  let w := h*h
  let raw := RandomFieldRAM.deterministicCode P
  let r := if seed then one else cur
  let rx := if seed then p+4*w else p+6*w
  let ry := if seed then p+5*w else p+7*w
  let u := controlState (cycleSelect seed) s
  obtain ⟨pick,rest⟩ := placed_append loc
  obtain ⟨stage,rest⟩ := placed_append rest
  obtain ⟨merge,commit⟩ := placed_append rest
  have pre : DetPath P s u 2 := control_run P e _ s pick st.base.pc st.base.live
  have un (i) (x : i ≠ 791) (y : i ≠ 792) : u.naturals i=s.naturals i := by
    simp [u,cycleSelect,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,
      Function.update_of_ne,x,y]
  have prepB : SegmentBase u (e+2) f := by
    refine ⟨?_,st.base.live,?_,(un _ (by decide) (by decide)).trans st.base.zero,
      (un _ (by decide) (by decide)).trans st.base.one,st.base.modulus,st.base.clear⟩
    · simp [u,cycleSelect,controlState,NatCommand.apply,st.base.pc,Nat.add_assoc]
    · constructor
      all_goals rw [un _ (by decide) (by decide)]
      all_goals first | exact st.base.ctrl.width | exact st.base.ctrl.accumulator | exact st.base.ctrl.work |
        exact st.base.ctrl.scratch | exact st.base.ctrl.generator | exact st.base.ctrl.product
  have prepL : SegmentLayout u src p h := by
    constructor
    all_goals rw [un _ (by decide) (by decide)]
    all_goals first | exact st.layout.table | exact st.layout.work₁ | exact st.layout.archive |
      exact st.layout.work₂ | exact st.layout.keepLeft | exact st.layout.one₁ | exact st.layout.one₂ |
      exact st.layout.cur₁ | exact st.layout.cur₂ | exact st.layout.temp | exact st.layout.width
  have ptrs : u.naturals 791=rx ∧ u.naturals 792=ry := by
    cases seed <;> simp [u,rx,ry,w,cycleSelect,controlState,NatCommand.apply,NatCommand.effect,
      NatCommand.copy,st.base.zero,st.layout.cur₁,st.layout.cur₂,st.layout.one₁,st.layout.one₂]
  have hrs : k.Represents f a (if seed then 1 else n) r := by
    cases seed <;> first | exact hn | exact h1
  have small {v : F[X]} (low : v.degree < f.degree) : v.natDegree < d := by
    by_cases zero : v=0
    · simpa only [zero,natDegree_zero] using hd
    · exact natDegree_lt_natDegree zero low
  have sm₁ := small hrs.1
  have sm₂ := small hrs.2.1
  have stageRows (j) (hj : j < d) : u.fields (rx+j)=r.1.coeff j ∧ u.fields (ry+j)=r.2.coeff j := by
    cases seed
    · exact ⟨st.rows.curX j hj,st.rows.curY j hj⟩
    · exact ⟨st.rows.seedX j hj,st.rows.seedY j hj⟩
  change d ≤ w at fits
  obtain ⟨c,v,loading,ready,args,first,second,saved,persistent,gapV,regsV,feeV,spaceV⟩ :=
    stage_segment_run P (e+2) src p h rx ry f cur r u prepB prepL hd fits (by omega) ptrs.1 ptrs.2
      (by change p+4*w ≤ rx ∧ rx+d ≤ p+8*w; cases seed <;> dsimp [rx] <;> omega)
      (by change p+4*w ≤ ry ∧ ry+d ≤ p+8*w; cases seed <;> dsimp [ry] <;> omega)
      st.rows.curX st.rows.curY (fun j hj => (stageRows j hj).1) (fun j hj => (stageRows j hj).2)
      sm₁ sm₂ st.rows.padX st.rows.padY stage
  have atV := RadicalProduct.advance_path I (pre.trans loading) (t:=t) entry
  obtain ⟨b,result,archive,spec,frame,gapB,regsB,feeB,spaceB⟩ :=
    segment_merge_run_framed k P I (t+(2+c)) (e+55) src p (p+8*w) h n (if seed then 1 else n)
      f a cur r hm hd fits hn hrs merge v atV ready args first second saved hs sep (by omega)
  let y := FieldRAM.run raw I (t+(2+c)+b)
  have layoutY : SegmentLayout y src p h := (prepL.keep regsV).keep regsB
  have seedAt (j) (hj : j < d) (mul : ℕ) (hmul : mul=4 ∨ mul=5) : y.fields (p+mul*w+j)=s.fields (p+mul*w+j) := by
    rcases hmul with rfl|rfl <;> exact (frame _ (by omega) (.inr (by omega)) (by omega)).trans (persistent _ (by omega))
  have px (j) (lo : d ≤ j) (hi : j < w) : y.fields (p+j)=0 :=
    (frame _ (by omega) (.inl (by omega)) (by omega)).trans ((first j hi).trans (coeff_eq_zero_of_natDegree_lt (by omega)))
  have py (j) (lo : d ≤ j) (hi : j < w) : y.fields (p+2*w+j)=0 :=
    (frame _ (by omega) (.inr (by omega)) (by omega)).trans ((second j hi).trans (coeff_eq_zero_of_natDegree_lt (by omega)))
  let next := k.merge f cur r
  obtain ⟨m,z,path,finished,rows,far,gapZ,regsZ,feeZ,spaceZ⟩ := commit_segment_run P
    (e+55+(segmentMergeCode k (e+55)).length) src p h f one next y result layoutY fits (by omega) archive
    (fun j hj => (seedAt j hj 4 (.inl rfl)).trans (st.rows.seedX j hj))
    (fun j hj => (seedAt j hj 5 (.inr rfl)).trans (st.rows.seedY j hj)) px py commit
  have atZ := RadicalProduct.advance_path I path (t:=t+(2+c)+b) rfl
  refine ⟨2+c+b+m,?_⟩; dsimp only
  rw [show t+(2+c+b+m)=t+(2+c)+b+m by omega,atZ]
  refine ⟨⟨?_,layoutY.keep regsZ,rows⟩,spec,?_,?_,?_,?_,?_⟩
  · convert finished using 1 <;> cases k <;> rfl
  · intro i hi
    exact (far _ (by omega)).trans ((frame i (by omega) (.inr (by omega)) (by omega)).trans (persistent i (by omega)))
  · exact fun i hi lt => (gapZ i (by omega)).trans ((gapB i hi lt).trans (gapV i hi (by omega)))
  · intro i hi x y
    exact (regsZ i hi).trans ((regsB i hi).trans ((regsV i hi).trans (un i x y)))
  · rw [feeZ,show y.fieldOps = _ from feeB,feeV]; unfold cycleFee; change s.fieldOps+_+_+_=_
    omega
  · change y.fieldSpace ≤ max v.fieldSpace (p+8*w+1) at spaceB
    change v.fieldSpace ≤ max s.fieldSpace (p+8*w) at spaceV
    exact spaceZ.trans (by dsimp only [w] at *; omega)

end ANTLocal.Ch20.FastFactor
end
