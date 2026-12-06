/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPDense

/-- The caller chooses strides and starting addresses. Projection uses a unit
stride through a row, while the first-combination halt test steps through one
column of the row-major sequence matrix. -/
def dotCode (entry ret : ℕ) : Program :=
  [.branchNatLt 1 0 (entry+1) ret, .fieldMul 8 2 3, .fieldAdd 7 7 8,
   .natAdd 2 2 4, .natAdd 3 3 5, .natAdd 1 1 6, .jump entry]

def Placed (P : Program) (entry ret : ℕ) : Prop :=
  ∀ i < 7, P[entry+i]? = (dotCode entry ret)[i]?

structure Params (s : State F) (L U V out scratch : ℕ) : Prop where
  extent : s.naturals 0 = L
  strideA : s.naturals 4 = U
  strideB : s.naturals 5 = V
  one : s.naturals 6 = 1
  dst : s.naturals 7 = out
  tmp : s.naturals 8 = scratch

structure Cursor (s : State F) (pc j A B U V : ℕ) : Prop where
  here : s.pc = pc
  live : s.status = .running
  index : s.naturals 1 = j
  addrA : s.naturals 2 = A+j*U
  addrB : s.naturals 3 = B+j*V

private theorem dot_step {F : Type*} [Ring F] (P : Program) (entry ret : ℕ)
    (s : State F) {j L A B U V dst tmp cap : ℕ}
    (loc : Placed P entry ret) (regs : Params s L U V dst tmp)
    (cur : Cursor s entry j A B U V) (hj : j<L) (dis : dst ≠ tmp)
    (s0 : s.fieldSpace≤cap) (sd : dst<cap) (st : tmp<cap)
    (sa : A+j*U<cap) (sb : B+j*V<cap) :
    let z := (step P)^[7] s
    Params z L U V dst tmp ∧ Cursor z entry (j+1) A B U V ∧
      z.fields dst=s.fields dst + s.fields (A+j*U)*s.fields (B+j*V) ∧
      (∀ a, a≠dst → a≠tmp → z.fields a=s.fields a) ∧
      (∀ r, r≠1 → r≠2 → r≠3 → z.naturals r=s.naturals r) ∧
      z.fieldOps=s.fieldOps+2 ∧ z.fieldSpace≤cap := by
  obtain ⟨l,u,v,one,d,t⟩ := regs
  obtain ⟨pc,live,ix,pa,pb⟩ := cur
  have c0 : P[entry]?=some (.branchNatLt 1 0 (entry+1) ret) := by simpa [dotCode] using loc 0 (by decide)
  have c1 : P[entry+1]?=some (.fieldMul 8 2 3) := loc 1 (by decide)
  have c2 : P[entry+2]?=some (.fieldAdd 7 7 8) := loc 2 (by decide)
  have c3 : P[entry+3]?=some (.natAdd 2 2 4) := loc 3 (by decide)
  have c4 : P[entry+4]?=some (.natAdd 3 3 5) := loc 4 (by decide)
  have c5 : P[entry+5]?=some (.natAdd 1 1 6) := loc 5 (by decide)
  have c6 : P[entry+6]?=some (.jump entry) := loc 6 (by decide)
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,ix,l,u,v,one,d,t,pa,pb,c0,c1,c2,c3,c4,c5,c6,hj,nextField,nextNat,
    touch, dis, Nat.add_assoc]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨rfl,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try (first | assumption | rfl | simp [Nat.add_mul, Nat.add_assoc, *])
  · intro a h k
    simp [Function.update_of_ne h,Function.update_of_ne k]
  · intro a h k l
    simp [Function.update_of_ne h,Function.update_of_ne k,Function.update_of_ne l]
  · omega

/-- From an initialized accumulator and two disjoint read streams, execute the
whole strided inner product. Both the exact field-operation increment and every
field address outside the two writable cells are accounted for. -/
theorem dot_run {F : Type*} [Ring F] (P : Program) (entry ret : ℕ) (s : State F)
    {L A B U V dst tmp cap : ℕ} (loc : Placed P entry ret)
    (regs : Params s L U V dst tmp) (cur : Cursor s entry 0 A B U V)
    (dis : dst≠tmp) (room : s.fieldSpace≤cap) (sd : dst<cap) (st : tmp<cap)
    (safeA : ∀ j<L, A+j*U<cap ∧ A+j*U≠dst ∧ A+j*U≠tmp)
    (safeB : ∀ j<L, B+j*V<cap ∧ B+j*V≠dst ∧ B+j*V≠tmp) :
    let z := (step P)^[7*L+1] s
    z.pc=ret ∧ z.status=.running ∧
      z.fields dst=s.fields dst + ∑ j ∈ Finset.range L, s.fields (A+j*U)*s.fields (B+j*V) ∧
      (∀ a, a≠dst → a≠tmp → z.fields a=s.fields a) ∧
      (∀ r, r≠1 → r≠2 → r≠3 → z.naturals r=s.naturals r) ∧
      z.fieldOps=s.fieldOps+2*L ∧ z.fieldSpace≤cap := by
  classical
  have loop (j : ℕ) (hj : j≤L) :
      let z := (step P)^[7*j] s
      Params z L U V dst tmp ∧ Cursor z entry j A B U V ∧
        z.fields dst=s.fields dst + ∑ i ∈ Finset.range j, s.fields (A+i*U)*s.fields (B+i*V) ∧
        (∀ a, a≠dst → a≠tmp → z.fields a=s.fields a) ∧
        (∀ r, r≠1 → r≠2 → r≠3 → z.naturals r=s.naturals r) ∧
        z.fieldOps=s.fieldOps+2*j ∧ z.fieldSpace≤cap := by
    induction j with
    | zero => simp [regs,cur,room]
    | succ j ih =>
      have lt : j<L := hj
      obtain ⟨r,c,acc,fields,nats,ops,space⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨ha,ad,atmp⟩ := safeA j lt
      obtain ⟨hb,bd,btmp⟩ := safeB j lt
      obtain ⟨r',c',acc',fields',nats',ops',space'⟩ :=
        dot_step P entry ret _ loc r c lt dis space sd st ha hb
      change _ ∧ _
      rw [show 7*(j+1)=7+7*j by omega,Function.iterate_add_apply]
      refine ⟨r',c',?_,fun a h k ↦ (fields' a h k).trans (fields a h k),
        fun a h k l ↦ (nats' a h k l).trans (nats a h k l),?_,space'⟩
      · rw [acc',acc,fields _ ad atmp,fields _ bd btmp,Finset.sum_range_succ,add_assoc]
      · rw [ops',ops]; omega
  obtain ⟨r,c,acc,fld,nat,ops,space⟩ := loop L le_rfl
  have f0 : P[entry]? = some (.branchNatLt 1 0 (entry+1) ret) := by simpa [dotCode] using loc 0 (by decide)
  dsimp only
  rw [Function.iterate_succ_apply']
  simp only [step,c.live,not_true_eq_false,↓reduceIte,c.here,f0,c.index,r.extent,lt_self_iff_false]
  exact ⟨rfl,rfl,acc,fld,nat,ops,space⟩

end ANTLocal.Ch18.MPDense
