/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
import Mathlib.Tactic

@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPArray
variable {F : Type*} [Ring F]

/-- Layout conversion between book order, reversed polynomial input, and
the odd/even protected tapes. Constants are stored without any field charge. -/
inductive Value where | copy | constant (z : ℤ)
deriving DecidableEq

def valueInst : Value → Instr
  | .copy => .fieldMove 93 91
  | .constant z => .fieldConst 93 z

def valueAt (m : Value) (s : State F) (a : ℕ) : F :=
  match m with | .copy => s.fields a | .constant z => z

def shift (back : Bool) (a stride : ℕ) := if back then a-stride else a+stride

def inc (back : Bool) (dst stride : ℕ) : Instr :=
  if back then .natSub dst dst stride else .natAdd dst dst stride

def code (m : Value) (backA backB : Bool) (entry ret : ℕ) : Program :=
  [.branchNatEq 90 96 ret (entry+1),valueInst m,.natSub 90 90 95,inc backA 91 92,
    inc backB 93 94,.jump entry]

def placed (P : Program) (m : Value) (x y : Bool) (e r : ℕ) :=
  ∀ i<6, P[e+i]?=(code m x y e r)[i]?

structure At (s : State F) (e A B U V n : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  count : s.naturals 90=n
  src : s.naturals 91=A
  srcStep : s.naturals 92=U
  dst : s.naturals 93=B
  dstStep : s.naturals 94=V
  one : s.naturals 95=1
  zero : s.naturals 96=0

private theorem body (P : Program) (m : Value) (x y : Bool) (e ret : ℕ) (s : State F)
    {A B U V n cap : ℕ} (loc : placed P m x y e ret) (h : At s e A B U V (n+1))
    (room : s.fieldSpace≤cap) (a : A<cap) (b : B<cap) :
    let z := (step P)^[6] s
    At z e (shift x A U) (shift y B V) U V n ∧ z.fields B=valueAt m s A ∧
    (∀ j, j≠B → z.fields j=s.fields j) ∧ (∀ j, j≠90 → j≠91 → j≠93 → z.naturals j=s.naturals j) ∧
    z.fieldOps=s.fieldOps ∧ z.fieldSpace≤cap := by
  have f0 : P[e]?=some (.branchNatEq 90 96 ret (e+1)) := by simpa [code] using loc 0 (by decide)
  have f1 : P[e+1]?=some (valueInst m) := loc 1 (by decide)
  have f2 : P[e+2]?=some (.natSub 90 90 95) := loc 2 (by decide)
  have f3 : P[e+3]?=some (inc x 91 92) := loc 3 (by decide)
  have f4 : P[e+4]?=some (inc y 93 94) := loc 4 (by decide)
  have f5 : P[e+5]?=some (.jump e) := loc 5 (by decide)
  obtain ⟨pc,live,n',a',u',b',v',one,zero⟩ := h
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  cases m <;> cases x <;> cases y <;>
    simp [inc,valueAt,valueInst,step,pc,live,n',zero,f0,f1,f2,f3,f4,f5,one,a',b',u',v',
      nextField,nextNat,touch] <;>
    refine ⟨⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals first | simpa [shift] using u' | simpa [shift] using v' | simpa [shift] using one |
    simpa [shift] using zero | (solve | simp [shift] | omega) |
    (intro j h; simp [Function.update_of_ne h]) |
    (intro j h i k; simp [Function.update_of_ne h,Function.update_of_ne i,Function.update_of_ne k])

/-- Copy or initialize the complete array, returning to a caller-selected
PC and preserving every register other than the three cursors. -/
theorem array_run (P : Program) (m : Value) (x y : Bool) (e ret : ℕ) (s : State F)
    (X Y : ℕ → ℕ) (U V n cap : ℕ) (loc : placed P m x y e ret) (h : At s e (X 0) (Y 0) U V n)
    (room : s.fieldSpace≤cap) (bounds : ∀ i<n, X i<cap ∧ Y i<cap)
    (srcStep : ∀ i<n, X (i+1)=shift x (X i) U)
    (dstStep : ∀ i<n, Y (i+1)=shift y (Y i) V)
    (apart : m=.copy → ∀ i<n, ∀ j<n, X i≠Y j)
    (unique : ∀ i<n, ∀ j<n, Y i=Y j → i=j) :
    let z := (step P)^[6*n+1] s
    z.pc=ret ∧ z.status=.running ∧ (∀ i<n, z.fields (Y i)=valueAt m s (X i)) ∧
    (∀ j, (∀ i<n, j≠Y i) → z.fields j=s.fields j) ∧
    (∀ j, j≠90 → j≠91 → j≠93 → z.naturals j=s.naturals j) ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace≤cap := by
  let atClock := fun i ↦ (step P)^[6*i] s
  have loop (i : ℕ) (hi : i≤n) :
      let v:=atClock i
      At v e (X i) (Y i) U V (n-i) ∧ (∀ j < i, v.fields (Y j)=valueAt m s (X j)) ∧
      (∀ j, (∀ k < i, j≠Y k) → v.fields j=s.fields j) ∧
      (∀ j, j≠90 → j≠91 → j≠93 → v.naturals j=s.naturals j) ∧ v.fieldOps=s.fieldOps ∧ v.fieldSpace≤cap := by
    induction i with
    | zero => simpa [atClock] using (show At s e (X 0) (Y 0) U V n ∧ s.fieldSpace≤cap from ⟨h,room⟩)
    | succ i ih =>
      have small : i<n := hi
      obtain ⟨state,data,fieldFrame,registers,fee,space⟩ := ih small.le
      obtain ⟨next,val,frm,nat,charge,cap'⟩ := body P m x y e ret (atClock i)
        (n:=n-(i+1)) loc (by rw [show n-(i+1)+1=n-i by omega]; exact state) space
        (bounds i small).1 (bounds i small).2
      have span : atClock (i+1) = (step P)^[6] (atClock i) := by
        change (step P)^[6*(i+1)] s=(step P)^[6] ((step P)^[6*i] s)
        rw [show 6*(i+1)=6+6*i by omega,Function.iterate_add_apply]
      dsimp only
      rw [span]
      refine ⟨by rw [srcStep i small,dstStep i small]; exact next,?_,?_,?_,charge.trans fee,cap'⟩
      · intro j hj
        by_cases same : j=i
        · subst j; rw [val]
          cases m with
          | constant _ => rfl
          | copy => exact fieldFrame _ fun k hk => apart rfl i small k (by omega)
        · rw [frm _ (fun eq ↦ same (unique j (by omega) i small eq))]
          exact data _ (by omega)
      · intro j missed
        exact (frm j (missed i (by omega))).trans (fieldFrame j (fun k hk ↦ missed k (by omega)))
      · intro j h0 h1 h3
        exact (nat j h0 h1 h3).trans (registers j h0 h1 h3)
  obtain ⟨atEnd,val,frame,nat,fee,space⟩ := loop n le_rfl
  have f0 : P[e]?=some (.branchNatEq 90 96 ret (e+1)) := by simpa [code] using loc 0 (by decide)
  have finished : step P (atClock n) = {atClock n with pc:=ret} := by
    simp [step,atEnd.pc,atEnd.live,f0,atEnd.count,atEnd.zero]
  dsimp only
  rw [Function.iterate_succ_apply',show (step P)^[6*n] s=atClock n from rfl,finished]
  exact ⟨rfl,atEnd.live,val,frame,nat,fee,space⟩
end ANTLocal.Ch18.MPArray
