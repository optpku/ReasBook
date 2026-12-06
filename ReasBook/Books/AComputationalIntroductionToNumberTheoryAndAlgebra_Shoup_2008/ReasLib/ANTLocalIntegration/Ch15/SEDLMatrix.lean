/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLColumn
import Mathlib.Tactic

/-! Bounded RAM elimination over every valuation column. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

def matrixHeader (exit : ℕ) : Program :=
  [.arithmetic .sub (reg 234) (imm 2) (dst 236), .branch .eq (reg 228) (reg 236) exit]

def matrixTail (again : ℕ) : Program := [.arithmetic .add (reg 228) (imm 1) (dst 228),jump again]

def matrixCode (pc : ℕ) : Program :=
  [assign (imm 0) 228] ++ (matrixHeader (pc+499) ++ (columnCode (pc+3) ++ matrixTail (pc+1)))

private def suffixColumns {d : ℕ} (k r : ℕ) (span : k+r=d) : List (Fin d) :=
  List.ofFn (fun j : Fin r => ⟨k+j.val, by have := j.isLt; omega⟩)

private theorem suffix_succ {d k r : ℕ} (h : k+(r+1)=d) :
    suffixColumns k (r+1) h = (⟨k,by omega⟩ : Fin d) :: suffixColumns (k+1) r (by omega) := by
  unfold suffixColumns
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply Fin.ext
  simp [Nat.add_comm,Nat.add_left_comm]

private theorem dimension_run {P : Program} {pc exit q w B n d tab flags k : ℕ} [Fact q.Prime]
    {u v : Fin n → ZMod q} {m : Memory} {s : Rows (ZMod q) n d}
    (head : Placed P pc (matrixHeader exit)) (L : TableLayout w n (d+2) tab flags B)
    (st : MatrixState m w tab flags k s u v) (safe : StoreBound B m) :
    ∃ a, BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B ∧ MatrixState a w tab flags k s u v ∧ a 236=(d:ℤ) := by
  let a := Function.update m 236 (d : ℤ)
  have b := safe 234
  rw [st.ports.length_,Int.natAbs_natCast] at b
  have setDim : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
    registerWrite_path (head 0 (by change 0<2; decide)) (congrArg some st.ports.length_)
      (rfl : ANTLocal.IntRAM.read m (imm 2)=some 2) (by simp [arithmetic]) rfl safe (by change d≤B; omega)
  have fr (j : ℕ) (h : j≠236) : a j=m j := Function.update_of_ne h _ _
  exact ⟨a,setDim,st.frame L ((fr _ (by decide)).trans st.col)
    (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega)),Function.update_self ..⟩

private theorem matrix_from {P : Program} {pc q w B n d tab flags : ℕ} [Fact q.Prime]
    (u v : Fin n → ZMod q) (head : Placed P (pc+1) (matrixHeader (pc+499)))
    (body : Placed P (pc+3) (columnCode (pc+3))) (tail : Placed P (pc+497) (matrixTail (pc+1)))
    (L : TableLayout w n (d+2) tab flags B) (fit : 2*q≤2^w)
    (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (k r : ℕ) (span : k+r=d) (m : Memory) (s : Rows (ZMod q) n d)
    (st : MatrixState m w tab flags k s u v) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc+1,m⟩ ⟨pc+499,z⟩ (2+r*(4+columnTicks n d w)) B ∧
      MatrixState z w tab flags d (sweep s (suffixColumns k r span)) u v := by
  induction r generalizing k m s with
  | zero =>
    have eq : k=d := by omega
    subst k
    obtain ⟨a,setDim,curr,dim⟩ := dimension_run head L st safe
    have finish : BoundedPath P ⟨pc+2,a⟩ ⟨pc+499,a⟩ 1 B := by
      simpa [comparison] using branch_path (head 1 (by change 1<2; decide)) (congrArg some curr.col)
        (congrArg some dim) (boundedPath_final setDim)
    exact ⟨a,by simpa using boundedPath_trans setDim finish,by simpa [suffixColumns,sweep] using curr⟩
  | succ t ih =>
    let c : Fin d := ⟨k,by omega⟩
    obtain ⟨a,setDim,curr,dim⟩ := dimension_run head L st safe
    have neq : (k:ℤ)≠(d:ℤ) := by omega
    have enter : BoundedPath P ⟨pc+2,a⟩ ⟨pc+3,a⟩ 1 B := by
      simpa [comparison,neq,Nat.add_assoc] using branch_path (head 1 (by change 1<2; decide))
        (congrArg some curr.col) (congrArg some dim) (boundedPath_final setDim)
    obtain ⟨z,ran,next⟩ := column_run s u v c a body L fit (room c) curr (boundedPath_final enter)
    let z' := Function.update z 228 ((k+1 : ℕ) : ℤ)
    have bump : BoundedPath P ⟨pc+497,z⟩ ⟨pc+498,z'⟩ 1 B :=
      registerWrite_path (tail 0 (by change 0<2; decide)) (congrArg some next.col)
        (rfl : ANTLocal.IntRAM.read z (imm 1)=some 1) (by simp [arithmetic,c]) rfl
        (boundedPath_final ran) (by
          have cap := safe 234
          rw [st.ports.length_,Int.natAbs_natCast] at cap
          change k+1≤B
          omega)
    have back : BoundedPath P ⟨pc+498,z'⟩ ⟨pc+1,z'⟩ 1 B := jump_path
      (tail 1 (by change 1<2; decide)) (boundedPath_final bump)
    have nz (j : ℕ) (h : j≠228) : z' j=z j := Function.update_of_ne h _ _
    have st' := next.frame L (show z' 228=((k+1 : ℕ) : ℤ) from Function.update_self ..)
      (fun j hj => nz j (by simp [portIds] at hj; omega)) (fun j hj => nz j (by omega))
    obtain ⟨zfin,rest,done_⟩ := ih (k+1) (by omega) z' (step s c) st' (boundedPath_final back)
    have all := boundedPath_trans setDim (boundedPath_trans enter (boundedPath_trans ran
      (boundedPath_trans bump (boundedPath_trans back rest))))
    refine ⟨zfin,boundedPath_mono all (by rw [Nat.succ_mul]; omega),?_⟩
    rw [suffix_succ]
    exact done_

/-- The bounded physical program traverses each valuation column in order,
including columns with no pivot. Both sampled-exponent columns are carried
through the same transformations and the final free-row markers are stored. -/
theorem matrix_run {P : Program} {pc q w B n d tab flags k : ℕ} [Fact q.Prime]
    (u v : Fin n → ZMod q) (s : Rows (ZMod q) n d) (m : Memory)
    (loc : Placed P pc (matrixCode pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (room : ∀ c : Fin d, tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags k s u v) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+499,z⟩ (3+d*(4+columnTicks n d w)) B ∧
      MatrixState z w tab flags d (sweep s (List.finRange d)) u v := by
  have top := placed_append (xs:=[assign (imm 0) 228]) loc
  have atHead : Placed P (pc+1) (matrixHeader (pc+499) ++ (columnCode (pc+3) ++ matrixTail (pc+1))) := top.2
  have sites := placed_append (xs:=matrixHeader (pc+499)) atHead
  have atBody : Placed P (pc+3) (columnCode (pc+3) ++ matrixTail (pc+1)) := sites.2
  have loop := placed_append (xs:=columnCode (pc+3)) atBody
  have atEnd := loop.2
  rw [columnCode_length,Nat.add_assoc] at atEnd
  let a := Function.update m 228 (0 : ℤ)
  have reset : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B := assign_path
    (top.1 0 (by decide)) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe (Nat.zero_le B)
  have fr (j : ℕ) (h : j≠228) : a j=m j := Function.update_of_ne h _ _
  have cfg := st.frame L (show a 228=((0 : ℕ) : ℤ) from Function.update_self ..)
    (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega))
  obtain ⟨z,ran,final_⟩ := matrix_from u v sites.1 loop.1 atEnd L fit room 0 d (by omega) a s cfg
    (boundedPath_final reset)
  have cols : suffixColumns 0 d (Nat.zero_add d) = List.finRange d := by
    unfold suffixColumns List.finRange
    congr 1
    funext x
    apply Fin.ext
    simp
  exact ⟨z,boundedPath_mono (boundedPath_trans reset ran) (by omega),cols ▸ final_⟩

/-- For the source's one-extra-row matrix, elimination costs cubic time
in the valuation count times a quadratic polynomial in the bit width. -/
theorem matrix_ticks_bound (d w : ℕ) :
    3+d*(4+columnTicks (d+1) d w) ≤ 1000*(d+1)^3*(w+1)^2 := by
  unfold columnTicks elimRowTicks negTicks rowTicks mulTicks cellTicks wordTicks coefficientTicks
  ring_nf
  omega

end ANTLocal.Ch15.SEDLElim
