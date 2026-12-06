/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPDense

/-- For the input ABI of Exercise 18.3.2, the weights occupy the first ell
cells, followed by 2M row-major vectors. The result is written immediately
after this input, preserving its coefficients for later rounds. -/
def projectionSetup : Program :=
  [.natConst 6 1, .natConst 19 0, .natConst 11 0, .natConst 4 1,
   .natAdd 10 1 1, .natAdd 13 0 19, .natConst 5 1, .natAdd 12 0 19,
   .natMul 14 0 10, .natAdd 14 14 13, .natAdd 8 14 10]

def projectionProgram : Program := projectionSetup ++ rowsCode 11 27 ++ [.halt]

def projectionInput {F : Type*} (ell M : ℕ) (s : Fin (2*M) → Fin ell → F)
    (p : Fin ell → F) : Input F :=
  ⟨[ell,M],List.ofFn p ++ (List.ofFn fun i ↦ List.ofFn (s i)).flatten⟩

private theorem prep_project {F : Type*} [Ring F] (ell M : ℕ) (s : Fin (2*M) → Fin ell → F)
    (p : Fin ell → F) :
    let I := projectionInput ell M s p
    let t := run projectionProgram I 11
    let R := 2*M
    let B := ell+R*ell
    MatrixRegs t ell R 0 ell 1 1 ell B (B+R) ∧ t.pc=11 ∧ t.status=.running ∧
      t.naturals 11=0 ∧ t.fields=(initial I).fields ∧ t.fieldOps=0 ∧ t.fieldSpace=I.fields.length := by
  have regs0 : (initial (projectionInput ell M s p)).naturals 0 = ell := rfl
  have regs1 : (initial (projectionInput ell M s p)).naturals 1 = M := rfl
  dsimp only
  simp [run,projectionProgram,projectionSetup,step,nextNat,initial,projectionInput,rowsCode,
    dotCode, Nat.add_comm,Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm]
  constructor <;> simp <;> ring_nf <;> simp

private theorem flat_read {F : Type*} (rows cols : ℕ) (s : Fin rows → Fin cols → F)
    (i : Fin rows) (j : Fin cols) :
    ((List.ofFn fun i ↦ List.ofFn (s i)).flatten)[i.val*cols+j.val]?=some (s i j) := by
  induction rows with
  | zero => exact Fin.elim0 i
  | succ rows ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [List.getElem?_append_left, j.isLt]
    · have idx : (k.succ.val*cols+j.val)=(List.ofFn (s 0)).length+(k.val*cols+j.val) := by
        simp [Fin.val_succ,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm]
      rw [idx,List.getElem?_append_right (by omega)]
      simpa using ih (fun t ↦ s t.succ) k

private theorem runadd {F : Type*} [Ring F] (P : Program) (I : Input F) (t0 n : ℕ) :
    run P I (t0+n)=(step P)^[n] (run P I t0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

attribute [local irreducible] run step

set_option maxHeartbeats 1600000 in
/-- The projection stage starts at the actual public dense input. After
exactly 4M ell field operations the continuation can read every projected
term, while the original weights and sequence remain in their input cells. -/
theorem project_input_run {F : Type*} [Ring F] (ell M : ℕ) (s : Fin (2*M) → Fin ell → F)
    (p : Fin ell → F) :
    let I := projectionInput ell M s p
    let B := ell+2*M*ell
    let z := run projectionProgram I (11+((7*ell+10)*(2*M)+1))
    z.pc=27 ∧ z.status=.running ∧
      (∀ i : Fin (2*M), z.fields (B+i.val)=∑ j, p j*s i j) ∧
      (∀ k<B, z.fields k=(initial I).fields k) ∧
      z.fieldOps=4*M*ell ∧ z.fieldSpace≤B+2*M+1 := by
  classical
  let I := projectionInput ell M s p
  let R := 2*M
  let B := ell+R*ell
  let t := run projectionProgram I 11
  obtain ⟨regs,pc,lv,ix,mem,ops,sp⟩ := prep_project ell M s p
  change t.fields=(initial I).fields at mem
  have len : I.fields.length=B := by
    simp [I,projectionInput,B,R,List.length_flatten, Function.comp_def, List.ofFn_const]
  have loc : RowsPlaced projectionProgram 11 27 := by
    intro i hi
    interval_cases i <;> decide
  have ca (j : ℕ) (h : j<ell) : 0+j*1<B+R+1 ∧ (0+j*1<B ∨ B+R≤0+j*1) ∧ 0+j*1≠B+R := by
    dsimp only [B];omega
  have bound (i : ℕ) (hi : i<R) (j : ℕ) (hj : j<ell) : ell+i*ell+j<B := by
    have h := Nat.mul_le_mul_right ell (Nat.succ_le_of_lt hi)
    dsimp only [B]
    rw [Nat.succ_mul] at h
    omega
  have ma (i : ℕ) (hi : i<R) (j : ℕ) (hj : j<ell) :
      ell+i*ell+j*1<B+R+1 ∧ (ell+i*ell+j*1<B ∨ B+R≤ell+i*ell+j*1) ∧ ell+i*ell+j*1≠B+R := by
    have := bound i hi j hj
    omega
  have sroom : t.fieldSpace≤B+R+1 := by rw [sp,len];omega
  have rr := rows_run projectionProgram 11 27 t (L:=ell) (R:=R) (A:=0) (B:=ell) (U:=1) (V:=1) (W:=ell) (dst:=B) (tmp:=B+R) (cap:=B+R+1) loc regs pc lv ix sroom
    (by omega : B+R≤B+R+1) (by omega : B+R<B+R+1) (Or.inr le_rfl) ca ma
  obtain ⟨endpc,endlive,values,frame,cost,space⟩ := rr
  dsimp only
  rw [runadd projectionProgram _ 11]
  refine ⟨endpc,endlive,?_,?_,?_,space⟩
  · intro i
    rw [values _ i.isLt, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.zero_add, Nat.mul_one, mem]
    change (I.fields[j.val]?).getD 0 * (I.fields[ell+i.val*ell+j.val]?).getD 0 = _
    have w : (List.ofFn p).length=ell := List.length_ofFn
    dsimp only [I,projectionInput]
    rw [List.getElem?_append_left (show j.val < (List.ofFn p).length by simpa only [w] using j.isLt),List.getElem?_ofFn,dif_pos j.isLt]
    rw [List.getElem?_append_right (by omega),w, show ell+i.val*ell+j.val-ell=i.val*ell+j.val by omega, flat_read]
    rfl
  · intro k hk
    change k<B at hk
    exact (frame k (Or.inl hk) (by omega)).trans (congrFun mem k)
  · rw [cost,ops]
    change 0+2*ell*(2*M)=4*M*ell
    ring

end ANTLocal.Ch18.MPDense
