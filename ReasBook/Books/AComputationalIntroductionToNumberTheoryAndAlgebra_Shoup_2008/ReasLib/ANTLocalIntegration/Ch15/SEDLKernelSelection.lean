/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMatrix
import Mathlib.Tactic

/-! Select the actual nonpivot row and identify its two sampled exponents. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

open scoped BigOperators

/-- Search the marker array for the first free row, with a variable store
address and a three-instruction continuation when the current flag is zero. -/
def freeSearch (pc : ℕ) : Program :=
  [assign (imm 0) 226, .arithmetic .add (reg 238) (reg 226) (dst 209),
   .branch .eq (ind 209) (imm 1) (pc+5),
   .arithmetic .add (reg 226) (imm 1) (dst 226), jump (pc+1)]

private theorem free_from {P : Program} {pc q w B n d tab flags c : ℕ} [Fact q.Prime]
    {s : Rows (ZMod q) n d} {u v : Fin n → ZMod q}
    (p : Fin n) (live : p ∈ s.free) (first : ∀ i ∈ s.free, p ≤ i)
    (loc : Placed P pc (freeSearch pc)) (L : TableLayout w n (d+2) tab flags B)
    (k r : ℕ) (span : k+r=p.val) (m : Memory) (st : MatrixState m w tab flags c s u v)
    (idx : m 226=(k:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc+1,m⟩ ⟨pc+5,z⟩ (2+4*r) B ∧ MatrixState z w tab flags c s u v ∧
      z 226 = (p.val : ℤ) := by
  have current (k : ℕ) (hk : k≤p.val) (m : Memory) (st : MatrixState m w tab flags c s u v)
      (idx : m 226=(k:ℤ)) (safe : StoreBound B m) :
      ∃ a, BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,a⟩ 1 B ∧ MatrixState a w tab flags c s u v ∧
        a 226=(k:ℤ) ∧ a 209=((flags+k : ℕ):ℤ) := by
    let a := Function.update m 209 ((flags+k : ℕ):ℤ)
    have cap := L.endFlags
    have room : flags+k≤B := by have := p.isLt; omega
    have putPtr : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,a⟩ 1 B :=
      registerWrite_path (loc 1 (by change 1<5; decide)) (congrArg some st.ports.mask) (congrArg some idx)
        (by simp [arithmetic]) rfl safe (by change flags+k≤B; exact room)
    have fr (j : ℕ) (h : j≠209) : a j=m j := Function.update_of_ne h _ _
    exact ⟨a,putPtr,st.frame L ((fr _ (by decide)).trans st.col)
      (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega)),
      (fr _ (by decide)).trans idx,Function.update_self ..⟩
  induction r generalizing k m with
  | zero =>
    have e : k=p.val := by omega
    subst k
    obtain ⟨a,ran,cur,idx,ptr⟩ := current _ le_rfl m st idx safe
    have flag := branch_path (loc 2 (by change 2<5; decide)) (indirect_read ptr)
      (rfl : ANTLocal.IntRAM.read a (imm 1)=some 1) (boundedPath_final ran)
    rw [cur.table.flag p,if_pos live] at flag
    have done_ : BoundedPath P ⟨pc+2,a⟩ ⟨pc+5,a⟩ 1 B := by simpa [comparison] using flag
    exact ⟨a,by simpa using boundedPath_trans ran done_,cur,idx⟩
  | succ r ih =>
    have lt : k<p.val := by omega
    let i : Fin n := ⟨k,lt.trans p.isLt⟩
    have dead : i ∉ s.free := fun h => (Nat.not_le_of_lt lt) (first i h)
    obtain ⟨a,ran,cur,idx,ptr⟩ := current _ lt.le m st idx safe
    have flag := branch_path (loc 2 (by change 2<5; decide)) (indirect_read ptr)
      (rfl : ANTLocal.IntRAM.read a (imm 1)=some 1) (boundedPath_final ran)
    rw [show a (flags+k)=0 by simpa [dead,i] using cur.table.flag i] at flag
    have noHit : BoundedPath P ⟨pc+2,a⟩ ⟨pc+3,a⟩ 1 B := by simpa [comparison,Nat.add_assoc] using flag
    let b := Function.update a 226 ((k+1 : ℕ):ℤ)
    have cap := L.endFlags
    have bump : BoundedPath P ⟨pc+3,a⟩ ⟨pc+4,b⟩ 1 B :=
      registerWrite_path (loc 3 (by change 3<5; decide)) (congrArg some idx)
        (rfl : ANTLocal.IntRAM.read a (imm 1)=some 1) (by simp [arithmetic]) rfl
        (boundedPath_final noHit) (by change k+1≤B; have := p.isLt; omega)
    have back : BoundedPath P ⟨pc+4,b⟩ ⟨pc+1,b⟩ 1 B := jump_path
      (loc 4 (by change 4<5; decide)) (boundedPath_final bump)
    have fr (j : ℕ) (h : j≠226) : b j=a j := Function.update_of_ne h _ _
    have cfg := cur.frame L ((fr _ (by decide)).trans cur.col)
      (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega))
    obtain ⟨z,remaining,out,pos⟩ := ih (k+1) (by omega) b cfg (Function.update_self ..) (boundedPath_final back)
    exact ⟨z,boundedPath_mono (boundedPath_trans ran (boundedPath_trans noHit (boundedPath_trans bump
      (boundedPath_trans back remaining)))) (by omega),out,pos⟩

theorem first_free_run {P : Program} {pc q w B n d tab flags c : ℕ} [Fact q.Prime]
    {s : Rows (ZMod q) n d} {u v : Fin n → ZMod q}
    (p : Fin n) (live : p ∈ s.free) (first : ∀ i ∈ s.free, p ≤ i)
    (loc : Placed P pc (freeSearch pc)) (L : TableLayout w n (d+2) tab flags B)
    (m : Memory) (st : MatrixState m w tab flags c s u v) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+5,z⟩ (3+4*n) B ∧ MatrixState z w tab flags c s u v ∧
      z 226 = (p.val : ℤ) := by
  let a := Function.update m 226 (0:ℤ)
  have reset : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B := assign_path
    (loc 0 (by change 0<5; decide)) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe (Nat.zero_le B)
  have fr (j : ℕ) (h : j≠226) : a j=m j := Function.update_of_ne h _ _
  have cfg := st.frame L ((fr _ (by decide)).trans st.col)
    (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega))
  obtain ⟨z,ran,out,idx⟩ := free_from p live first loc L 0 p.val (by omega) a cfg (Function.update_self ..)
    (boundedPath_final reset)
  exact ⟨z,boundedPath_mono (boundedPath_trans reset ran) (by have := p.isLt; omega),out,idx⟩

set_option maxRecDepth 10000 in
/-- The final nonpivot row is chosen by running the marker scan after the
full matrix program. Both sampled linear combinations remain in their
actual adjacent RAM words, with a certified nonzero dependency. -/
theorem relation_kernel_run {P : Program} {pc q w B n d tab flags k : ℕ} [Fact q.Prime]
    (more : d<n) (A : Fin n → Fin d → ZMod q) (u v : Fin n → ZMod q) (m : Memory)
    (loc : Placed P pc (matrixCode pc ++ freeSearch (pc+499))) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k (initial A) u v) (safe : StoreBound B m) :
    let s := sweep (initial A) (List.finRange d)
    ∃ z, ∃ i : Fin n, BoundedPath P ⟨pc,m⟩ ⟨pc+504,z⟩ (6+d*(4+columnTicks n d w)+4*n) B ∧
      MatrixState z w tab flags d s u v ∧ z 226=(i.val : ℤ) ∧ i∈s.free ∧ (∀ j ∈ s.free, i ≤ j) ∧ s.witness i i≠0 ∧
      (∀ j : Fin d, ∑ t : Fin n,s.witness i t*A t j=0) ∧
      NaturalWord z (entry tab w (d+2) i d) (2*w) (column s u i).val ∧
      NaturalWord z (entry tab w (d+2) i (d+1)) (2*w) (column s v i).val := by
  let s := sweep (initial A) (List.finRange d)
  change ∃ z, ∃ i : Fin n, _ ∧ MatrixState z w tab flags d s u v ∧ _
  have parts := placed_append (xs:=matrixCode pc) loc
  have tail := parts.2
  have length_ : (matrixCode pc).length=499 := by
    simp only [matrixCode,List.length_append,columnCode_length]
    rfl
  rw [length_] at tail
  obtain ⟨a,ran,out⟩ := matrix_run u v (initial A) m parts.1 L fit room st safe
  obtain ⟨i,live,diag,cancel,first⟩ := kernel (A:=A) more
  obtain ⟨z,found,final_,idx⟩ := first_free_run i live first tail L a out (boundedPath_final ran)
  refine ⟨z,i,boundedPath_mono (boundedPath_trans ran found) (by omega),final_,idx,live,first,diag,cancel,?_,?_⟩
  · simpa [payload] using final_.table.row i d (by omega)
  · simpa [payload] using final_.table.row i (d+1) (by omega)

end ANTLocal.Ch15.SEDLElim
