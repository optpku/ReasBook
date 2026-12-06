/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentCycle
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

theorem SegmentLoopAt.transport {F : Type*} [Field F] {s z : State F} {e pc src p h : ℕ}
    {f : F[X]} {one cur : F[X] × F[X]} (st : SegmentLoopAt s e src p h f one cur)
    (here : z.pc=pc) (live : z.status=.running) (fields : z.fields=s.fields)
    (regs : ∀ i, i ≤ 790 → z.naturals i=s.naturals i) : SegmentLoopAt z pc src p h f one cur := by
  refine ⟨⟨here,live,?_,(regs _ (by decide)).trans st.base.zero,(regs _ (by decide)).trans st.base.one,
    fun i hi => (congrFun fields i).trans (st.base.modulus i hi),
    fun i hi => (congrFun fields _).trans (st.base.clear i hi)⟩,?_,?_⟩
  · constructor
    all_goals rw [regs _ (by decide)]
    all_goals first | exact st.base.ctrl.width | exact st.base.ctrl.accumulator | exact st.base.ctrl.work |
      exact st.base.ctrl.scratch | exact st.base.ctrl.generator | exact st.base.ctrl.product
  · constructor
    all_goals rw [regs _ (by decide)]
    all_goals first | exact st.layout.table | exact st.layout.work₁ | exact st.layout.archive |
      exact st.layout.work₂ | exact st.layout.keepLeft | exact st.layout.one₁ | exact st.layout.one₂ |
      exact st.layout.cur₁ | exact st.layout.cur₂ | exact st.layout.temp | exact st.layout.width
  · exact ⟨fun j hj => (congrFun fields _).trans (st.rows.seedX j hj),
      fun j hj => (congrFun fields _).trans (st.rows.seedY j hj),
      fun j hj => (congrFun fields _).trans (st.rows.curX j hj),
      fun j hj => (congrFun fields _).trans (st.rows.curY j hj),
      fun j a b => (congrFun fields _).trans (st.rows.padX j a b),
      fun j a b => (congrFun fields _).trans (st.rows.padY j a b)⟩

def digitEnd (k : SegmentKind) (e : ℕ) := (e+cycleLength k+1)+cycleLength k
def digitCode (k : SegmentKind) (e : ℕ) : Program :=
  segmentCycleCode k false e ++
    ([det (.branchNatEq 804 ctlZero (digitEnd k e) (e+cycleLength k+1))] ++
      segmentCycleCode k true (e+cycleLength k+1))

theorem digitCode_length (k : SegmentKind) (e : ℕ) : (digitCode k e).length=2*cycleLength k+1 := by
  simp only [digitCode,List.length_append,segmentCycle_length,List.length_cons,List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem segment_digit_run {F : Type*} [Field F] [Fintype F] (k : SegmentKind) (b : Bool)
    (P : Program) (I : FieldRAM.Input F) (t e src p h n : ℕ) (f : F[X])
    (a : AdjoinRoot f) (one cur : F[X] × F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : SegmentLoopAt s e src p h f one cur) (flag : s.naturals 804=b.toNat)
    (h1 : k.Represents f a 1 one) (hn : k.Represents f a n cur)
    (loc : Placed P e (digitCode k e)) :
    ∃ ticks out, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentLoopAt z (digitEnd k e) src p h f one out ∧
             k.Represents f a (2*n+b.toNat) out ∧
             (∀ i, p+8*(h*h) < i → z.fields i=s.fields i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i<src → z.fields i=s.fields i) ∧
             (∀ i, 753 < i → i≠791 → i≠792 → z.naturals i=s.naturals i) ∧
             z.fieldOps ≤ s.fieldOps+2*cycleFee k f.natDegree h ∧
             z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)+1) := by
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨dbl,rest⟩ := placed_append loc
  obtain ⟨branch,add⟩ := placed_append rest
  rw [segmentCycle_length] at branch add
  have gate : P[e+cycleLength k]? =
      some (det (.branchNatEq 804 ctlZero (digitEnd k e) (e+cycleLength k+1))) :=
    branch 0 (by simp)
  obtain ⟨u,stX,repX,fieldsX,gapX,regsX,feeX,spaceX⟩ :=
    segment_cycle_run k false P I t e src p h n f a one cur hm hd fits hs sep s entry st h1 hn dbl
  let x := FieldRAM.run raw I (t+u)
  let double := k.merge f cur cur
  change SegmentLoopAt x (e+cycleLength k) src p h f one double at stX
  change k.Represents f a (n+n) double at repX
  have br := eq_branch_run P x gate stX.base.pc stX.base.live
  have xFlag : x.naturals 804=b.toNat := (regsX _ (by decide) (by decide) (by decide)).trans flag
  rw [xFlag,stX.base.zero] at br
  cases b with
  | false =>
    rw [if_pos (by rfl)] at br
    let y : State F := {x with pc:=digitEnd k e}
    have atY := RadicalProduct.advance_path I br (t:=t+u) rfl
    refine ⟨u+1,double,?_⟩; dsimp only; rw [←Nat.add_assoc,atY]
    refine ⟨stX.transport (z:=y) rfl stX.base.live rfl (fun _ _ => rfl),?_,fieldsX,gapX,regsX,?_,spaceX⟩
    · simpa only [Bool.toNat_false,Nat.add_zero,two_mul] using repX
    · change x.fieldOps ≤ _
      change x.fieldOps=s.fieldOps+_ at feeX; omega
  | true =>
    rw [if_neg (by decide)] at br
    let y : State F := {x with pc:=e+cycleLength k+1}
    have atY := RadicalProduct.advance_path I br (t:=t+u) rfl
    obtain ⟨v,stZ,repZ,fieldsZ,gapZ,regsZ,feeZ,spaceZ⟩ :=
      segment_cycle_run k true P I (t+u+1) (e+cycleLength k+1) src p h (n+n) f a one double hm hd
        fits hs sep y atY (stX.transport rfl stX.base.live rfl (fun _ _ => rfl)) h1 repX add
    refine ⟨u+1+v,k.merge f double one,?_⟩; dsimp only; rw [show t+(u+1+v)=t+u+1+v by omega]
    refine ⟨stZ,?_,fun i hi => (fieldsZ i hi).trans (fieldsX i hi),
      fun i hi lt => (gapZ i hi lt).trans (gapX i hi lt),fun i hi j l => (regsZ i hi j l).trans (regsX i hi j l),?_,?_⟩
    · simpa only [Bool.toNat_true,two_mul,if_true] using repZ
    · rw [feeZ]; change x.fieldOps+_≤_
      change x.fieldOps=s.fieldOps+_ at feeX; omega
    · change x.fieldSpace ≤ _ at spaceX
      exact spaceZ.trans (by change max x.fieldSpace _ ≤ _; omega)

end ANTLocal.Ch20.FastFactor
end
