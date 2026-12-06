/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentJoin
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp

def segmentJoinCode (k : SegmentKind) (e : ℕ) : Program :=
  match k with
  | .trace => segmentTraceCode e
  | .norm => segmentNormCode e

def segmentMergeCode (k : SegmentKind) (e : ℕ) : Program :=
  segmentPairCode e ++ segmentJoinCode k (e+305)

def segmentJoinFee (k : SegmentKind) (d : ℕ) : ℕ :=
  match k with
  | .trace => 2*d
  | .norm => 4*d*d

private theorem join_run {F : Type*} [Field F] (k : SegmentKind)
    (P : Program) (I : FieldRAM.Input F) (t e src p temp h : ℕ)
    (f giant a b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (as_ : a.natDegree < f.natDegree) (bs : b.natDegree < f.natDegree)
    (loc : Placed P e (segmentJoinCode k e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src p temp h 0 f giant b)
    (left : ∀ j < f.natDegree, s.fields (p+h*h+j) = a.coeff j) (hp : 9*f.natDegree+3 ≤ p)
    (ht : p+h*h+f.natDegree ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+(segmentJoinCode k e).length) f ((k.join a b)%ₘf) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i ≠ temp → z.fields i = s.fields i) ∧
             (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
             z.fieldOps = s.fieldOps+segmentJoinFee k f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  cases k with
  | trace => exact segment_trace_run_framed P I t e src p temp h f giant a b hm hd as_ bs loc s entry st left hp ht
  | norm =>
    obtain ⟨t',ready,frame,regs,fee,space⟩ :=
      segment_norm_run_framed P I t e src p temp h f giant a b hm hd as_ bs loc s entry st left hp
    exact ⟨t',ready,fun i hi _ => frame i hi,regs,fee,space.trans (by omega)⟩

set_option maxRecDepth 8192 in
/-- A physical binary trace or norm merge. Both returned polynomials collectively
represent a segment of length m+n and the second is ready in the GCD input bank. -/
theorem segment_merge_run_framed {F : Type*} [Field F] [Fintype F] (k : SegmentKind)
    (P : Program) (I : FieldRAM.Input F) (t e src p temp h m n : ℕ)
    (f : F[X]) (a : AdjoinRoot f) (l r : F[X] × F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (fits : f.natDegree ≤ h*h)
    (hl : k.Represents f a m l) (hr : k.Represents f a n r)
    (loc : Placed P e (segmentMergeCode k e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : BabyAt s e src h f l.1 1) (args : ComposeArgs s src p temp h h)
    (first : ∀ j < h*h, s.fields (p+j) = r.1.coeff j)
    (second : ∀ j < h*h, s.fields (p+2*(h*h)+j) = r.2.coeff j)
    (saved : ∀ j < f.natDegree, s.fields (p+3*(h*h)+j) = l.2.coeff j)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p) (room : p+4*(h*h) ≤ temp) :
    let out := k.merge f l r
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+(segmentMergeCode k e).length) f out.2 ∧
             (∀ j < f.natDegree, z.fields (p+h*h+j) = out.1.coeff j) ∧
             k.Represents f a (m+n) out ∧
             (∀ i, src+h*f.natDegree ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
                i ≠ temp → z.fields i=s.fields i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i<src → z.fields i=s.fields i) ∧
             (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
             z.fieldOps = s.fieldOps+4*f.natDegree*f.natDegree*h+
               2*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h))+segmentJoinFee k f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  obtain ⟨pair,join⟩ := placed_append loc
  have len : (segmentPairCode e).length = 305 := rfl
  rw [len] at join
  have small {x : F[X]} (h : x.degree < f.degree) : x.natDegree < f.natDegree :=
    by
      by_cases hx : x=0
      · simpa only [hx,Polynomial.natDegree_zero] using hd
      · exact natDegree_lt_natDegree hx h
  obtain ⟨u,ready,archive,far,gapU,regU,fee,space⟩ := segment_pair_run_framed P I t e src p temp h
    f l.1 r.1 r.2 hm hd fits (small hl.1) (small hr.1) (small hr.2.1) pair s entry st args
    first second hs sep (by omega)
  let x := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+u)
  let w := h*h
  have ag (j) (hj : j < f.natDegree) : x.fields (p+2*w+h*h+j) = l.2.coeff j := by
    have shift : p+2*w+h*h+j = p+3*(h*h)+j := by dsimp [w]; omega
    rw [shift]
    exact (far _ (by omega) (.inr (by omega)) (by omega)).trans (saved j hj)
  have bs := natDegree_modByMonic_lt (r.2.comp l.1) hm (fun eq => by simp [eq] at hd)
  obtain ⟨v, result,frame,regV,feeV,spaceV⟩ := join_run k P I (t+u) (e+305) src (p+2*w) temp h
    f (advanceBaby f l.1 1 h) l.2 ((r.2.comp l.1)%ₘf) hm hd (small hl.2.1) bs
    join x rfl ready ag (by omega) (by dsimp [w]; omega)
  refine ⟨u+v,?_⟩; dsimp only; rw [←Nat.add_assoc]
  refine ⟨?_,?_,k.merge_spec hm hl hr,?_,?_,?_,?_,?_⟩
  · simpa only [segmentMergeCode,SegmentKind.merge,List.length_append,len,Nat.add_assoc] using result
  · intro j hj
    exact (frame _ (by omega) (by omega)).trans (archive j hj)
  · intro i hi fi ne
    exact (frame i (by omega) ne).trans (far i hi fi ne)
  · exact fun i hi lt => (frame i hi (by omega)).trans (gapU i hi lt)
  · exact fun i hi => (regV i hi).trans (regU i hi)
  · exact feeV.trans (congrArg (· + segmentJoinFee k f.natDegree) fee)
  · change x.fieldSpace ≤ max s.fieldSpace (temp+1) at space
    exact spaceV.trans (by omega)

theorem segment_merge_run {F : Type*} [Field F] [Fintype F] (k : SegmentKind)
    (P : Program) (I : FieldRAM.Input F) (t e src p temp h m n : ℕ)
    (f : F[X]) (a : AdjoinRoot f) (l r : F[X] × F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (fits : f.natDegree ≤ h*h)
    (hl : k.Represents f a m l) (hr : k.Represents f a n r)
    (loc : Placed P e (segmentMergeCode k e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : BabyAt s e src h f l.1 1) (args : ComposeArgs s src p temp h h)
    (first : ∀ j < h*h, s.fields (p+j) = r.1.coeff j)
    (second : ∀ j < h*h, s.fields (p+2*(h*h)+j) = r.2.coeff j)
    (saved : ∀ j < f.natDegree, s.fields (p+3*(h*h)+j) = l.2.coeff j)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p) (room : p+4*(h*h) ≤ temp) :
    let out := k.merge f l r
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (e+(segmentMergeCode k e).length) f out.2 ∧
             (∀ j < f.natDegree, z.fields (p+h*h+j) = out.1.coeff j) ∧
             k.Represents f a (m+n) out ∧
             (∀ i, src+h*f.natDegree ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
                i ≠ temp → z.fields i=s.fields i) ∧
             z.fieldOps = s.fieldOps+4*f.natDegree*f.natDegree*h+
               2*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h))+segmentJoinFee k f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  obtain ⟨n,result,r1,spec,frame,_,_,ops,space⟩ := segment_merge_run_framed k P I t e src p temp h m n
    f a l r hm hd fits hl hr loc s entry st args first second saved hs sep room
  exact ⟨n,result,r1,spec,frame,ops,space⟩

end ANTLocal.Ch20.FastFactor
end
