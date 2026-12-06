/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
import Mathlib.Tactic

/-! Reload an explicit list of RAM registers from a relocatable heap
descriptor. Register 258 anchors the descriptor across relation attempts. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

def loadOne (off i : ℕ) : Program :=
  [.arithmetic .add (reg 258) (imm (off+i)) (dst 257),assign (ind 257) i]
def reload (off : ℕ) (ports : List ℕ) : Program := ports.flatMap (loadOne off)

theorem reload_length (off : ℕ) (ports : List ℕ) : (reload off ports).length=2*ports.length := by
  induction ports with
  | nil => rfl
  | cons i xs ih => simp [reload,List.flatMap_cons,loadOne] at *; omega

theorem reload_run {P : Program} {B H off : ℕ} (ports : List ℕ) (pc : ℕ) (m : Memory)
    (loc : Placed P pc (reload off ports)) (anchor : m 258=(H:ℤ)) (high : 259≤H)
    (regs : ∀ j∈ports, j<257) (room : ∀ j∈ports, H+off+j≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+2*ports.length,z⟩ (2*ports.length) B ∧
      (∀ j∈ports, z j=m (H+off+j)) ∧ ∀ j, j≠257 → j∉ports → z j=m j := by
  induction ports generalizing pc m with
  | nil => exact ⟨m,by simpa using (path_refl (P:=P) (s:=⟨pc,m⟩) safe),by simp,by simp⟩
  | cons i xs ih =>
    have site := placed_append (xs:=loadOne off i) loc
    have low := regs i (by simp)
    have fits := room i (by simp)
    let a := Function.update m 257 ((H+off+i:ℕ):ℤ)
    let b := Function.update a i (m (H+off+i))
    have p1 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
      registerWrite_path (site.1 0 (by change 0<2; decide)) (congrArg some anchor)
        (rfl : ANTLocal.IntRAM.read m (imm (off+i))=some (off+i:ℕ)) (by simp [arithmetic,add_assoc]) rfl
        safe (by change H+off+i≤B; exact fits)
    have atPtr : a (H+off+i)=m (H+off+i) := Function.update_of_ne (by omega) _ _
    have p2 : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B :=
      assign_path (site.1 1 (by change 1<2; decide))
        ((indirect_read (show a 257=((H+off+i:ℕ):ℤ) from Function.update_self ..)).trans (congrArg some atPtr))
        (boundedPath_final p1) (safe _)
    have keep (j : ℕ) (ne : j≠i) (scratch : j≠257) : b j=m j :=
      (Function.update_of_ne ne _ _).trans (Function.update_of_ne scratch _ _)
    obtain ⟨z,path,vals,fr⟩ := ih (pc+2) b site.2 ((keep _ (by omega) (by decide)).trans anchor)
      (fun j hj=>regs _ (by simp [hj])) (fun j hj=>room _ (by simp [hj])) (boundedPath_final p2)
    have landing : pc+2+2*xs.length=pc+2*(i::xs).length := by simp; omega
    rw [landing] at path
    refine ⟨z,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans p2 path)) (by simp; omega),?_,?_⟩
    · intro j hj
      by_cases member : j∈xs
      · exact (vals _ member).trans (keep _ (by omega) (by omega))
      · have eq : j=i := by simpa [member] using hj
        subst j
        exact (fr i (by omega) member).trans (Function.update_self ..)
    · intro j scratch absent
      have ne : j≠i ∧ j∉xs := by simpa using absent
      exact (fr j scratch ne.2).trans (keep j ne.1 scratch)

end ANTLocal.Ch15.SEDLRowPack
