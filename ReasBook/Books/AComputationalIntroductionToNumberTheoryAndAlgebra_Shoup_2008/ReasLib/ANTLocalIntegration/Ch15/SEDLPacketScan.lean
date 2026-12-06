/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLArchivedWords
import Mathlib.Tactic

/-! Retain a payload pointer and its true width for each signed-integer field
in an already archived input packet. The cursor starts at its first sign. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine CRT.BinaryMerge

def recordWrites (r : ℕ) : List ControlWrite :=
  [⟨0,.add,reg 0,imm 1⟩,⟨r+1,.add,.indirect 0,imm 0⟩,
   ⟨r,.add,reg 0,imm 1⟩,⟨0,.add,reg r,reg (r+1)⟩]

def scan : ℕ → ℕ → List ControlWrite
  | _,0 => []
  | r,n+1 => recordWrites r ++ scan (r+2) n

def Saved (m : Memory) (r s : ℕ) : List ℕ → Prop
  | [] => True
  | k::ks => m r=((s+2:ℕ):ℤ) ∧ m (r+1)=(k:ℤ) ∧ Saved m (r+2) (s+2+k) ks

private theorem connect {B : ℕ} {xs ys : List ControlWrite} {m n z : Memory}
    (a : ControlTrace B xs m n) (b : ControlTrace B ys n z) : ControlTrace B (xs++ys) m z := by
  induction a with
  | empty=>exact b
  | next x y z f tail ih=>exact .next x y z f (ih b)

private theorem record_trace (m : Memory) (r s k B : ℕ) (rpos : 0<r) (low : r+2≤s)
    (room : s+2+k≤B) (start : m 0=(s:ℤ)) (hdr : m (s+1)=(k:ℤ)) :
    ∃ z, ControlTrace B (recordWrites r) m z ∧ z 0=((s+2+k:ℕ):ℤ) ∧
      z r=((s+2:ℕ):ℤ) ∧ z (r+1)=(k:ℤ) ∧
      ∀ j, j≠0 → j≠r → j≠r+1 → z j=m j := by
  let a:=Function.update m 0 ((s+1:ℕ):ℤ)
  let b:=Function.update a (r+1) (k:ℤ)
  let c:=Function.update b r ((s+2:ℕ):ℤ)
  let z:=Function.update c 0 ((s+2+k:ℕ):ℤ)
  have addr : a 0=((s+1:ℕ):ℤ) := Function.update_self ..
  have mem : a (s+1)=(k:ℤ) := (Function.update_of_ne (by omega) _ _).trans hdr
  have tr : ControlTrace B (recordWrites r) m z := by
    apply ControlTrace.next (x:=(s:ℤ)) (y:=1) (z:=((s+1:ℕ):ℤ))
    · exact congrArg some start
    · rfl
    · simp [arithmetic]
    · change s+1≤B;omega
    change ControlTrace B ((recordWrites r).drop 1) a z
    apply ControlTrace.next (x:=(k:ℤ)) (y:=0) (z:=(k:ℤ))
    · simp only [ANTLocal.IntRAM.read,addr,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,mem]
    · rfl
    · simp [arithmetic]
    · change k≤B;omega
    change ControlTrace B ((recordWrites r).drop 2) b z
    apply ControlTrace.next (x:=((s+1:ℕ):ℤ)) (y:=1) (z:=((s+2:ℕ):ℤ))
    · exact congrArg some ((Function.update_of_ne (by omega) _ _).trans addr)
    · rfl
    · simp [arithmetic];ring
    · change s+2≤B;omega
    change ControlTrace B ((recordWrites r).drop 3) c z
    apply ControlTrace.next (x:=((s+2:ℕ):ℤ)) (y:=(k:ℤ)) (z:=((s+2+k:ℕ):ℤ))
    · exact congrArg some (Function.update_self ..)
    · exact congrArg some ((Function.update_of_ne (by omega) _ _).trans (Function.update_self ..))
    · simp [arithmetic]
    · exact room
    exact .empty _
  exact ⟨z,tr,Function.update_self ..,by simp [z,c,Function.update_of_ne (show r≠0 by omega)],
    by simp [z,c,b],
    fun j j0 jr j1=>by simp [z,c,b,a,Function.update_of_ne,j0,jr,j1]⟩

theorem scan_trace (ws : List ℕ) (r s B : ℕ) (m : Memory) (rpos : 0<r)
    (low : r+2*ws.length≤s) (room : s+span ws≤B) (atSign : m 0=(s:ℤ))
    (heads : HeaderChain m (s+1) ws) :
    ∃ z, ControlTrace B (scan r ws.length) m z ∧ Saved z r s ws ∧ z 0=((s+span ws:ℕ):ℤ) ∧
      ∀ j, j≠0 → (j<r ∨ r+2*ws.length≤j) → z j=m j := by
  induction ws generalizing r s m with
  | nil=>exact ⟨m,.empty _,trivial,atSign,fun _ _ _=>rfl⟩
  | cons k ks ih=>
    have span' : span (k::ks)=k+2+span ks := rfl
    rw [span'] at room
    have small : r+2≤s := by simp only [List.length_cons] at low;omega
    obtain ⟨a,first,start,ptr,width,frame⟩:=record_trace m r s k B rpos small (by omega) atSign heads.1
    have nextHeads : HeaderChain a ((s+2+k)+1) ks := by
      have moved := chain_transport heads.2 (z:=a) (fun j hj=>frame _ (by omega) (by omega) (by omega))
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using moved
    obtain ⟨z,last,rest,cursor,tail⟩:=ih (r+2) (s+2+k) a (by omega)
      (by simp only [List.length_cons] at low;omega) (by omega) start nextHeads
    refine ⟨z,connect first last,⟨(tail _ (by omega) (.inl (by omega))).trans ptr,
      (tail _ (by omega) (.inl (by omega))).trans width,rest⟩,?_,?_⟩
    · rw [cursor,span'];congr 1;omega
    · intro j j0 outside
      simp only [List.length_cons] at outside
      exact (tail _ j0 (by omega)).trans (frame _ j0 (by omega) (by omega))

end ANTLocal.Ch15.SEDLPacket
