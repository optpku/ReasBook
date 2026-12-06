/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPortReload
import Mathlib.Tactic

/-! Store specified scalar ports in a relocatable external descriptor.
Sources, the descriptor anchor, and all unrelated heap cells are preserved. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

def storePair (v : ℕ × ℕ) : Program :=
  [.arithmetic .add (reg 258) (imm v.1) (dst 257), .arithmetic .add (reg v.2) (imm 0) (.indirect 257)]
def storePairs (xs : List (ℕ × ℕ)) : Program := xs.flatMap storePair

theorem store_pairs_length (xs : List (ℕ × ℕ)) : (storePairs xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [storePairs,storePair,List.flatMap_cons] at *; omega

theorem store_pairs_run {P : Program} {B H : ℕ} (xs : List (ℕ × ℕ)) (pc : ℕ) (m : Memory)
    (loc : Placed P pc (storePairs xs)) (anchor : m 258=(H:ℤ)) (high : 259≤H)
    (regs : ∀ x∈xs,x.2<257) (room : ∀ x∈xs,H+x.1≤B) (distinct : (xs.map Prod.fst).Nodup) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+2*xs.length,z⟩ (2*xs.length) B ∧
      (∀ x∈xs,z (H+x.1)=m x.2) ∧ ∀ j, j≠257 → (∀x∈xs,j≠H+x.1) → z j=m j := by
  induction xs generalizing pc m with
  | nil => exact ⟨m,by simpa using path_refl (P:=P) (s:=⟨pc,m⟩) safe,by simp,by simp⟩
  | cons v vs ih =>
    have p := placed_append (xs:=storePair v) loc
    have enough := room v (by simp)
    have src := regs v (by simp)
    let a := Function.update m 257 ((H+v.1:ℕ):ℤ)
    let b := Function.update a (H+v.1) (m v.2)
    have p1 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
      registerWrite_path (p.1 0 (by change 0<2; decide)) (congrArg some anchor) (rfl : ANTLocal.IntRAM.read m (imm v.1)=some (v.1:ℤ))
        (by simp [arithmetic]) rfl safe (by change H+v.1≤B;exact enough)
    have arg : a v.2=m v.2 := Function.update_of_ne (by omega) _ _
    have p2 : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B :=
      registerWrite_path (p.1 1 (by change 1<2; decide)) (congrArg some arg) (rfl : ANTLocal.IntRAM.read a (imm 0)=some 0)
        (by simp [arithmetic]) (indirect_address (show a 257=((H+v.1:ℕ):ℤ) from Function.update_self ..)) (boundedPath_final p1) (safe _)
    have stable (j : ℕ) (n1 : j≠257) (n2 : j≠H+v.1) : b j=m j :=
      (Function.update_of_ne n2 _ _).trans (Function.update_of_ne n1 _ _)
    have nd := List.nodup_cons.mp distinct
    obtain ⟨z,path,vals,keep⟩ := ih (pc+2) b p.2 ((stable _ (by decide) (by omega)).trans anchor)
      (fun x hx=>regs _ (by simp [hx])) (fun x hx=>room _ (by simp [hx])) nd.2 (boundedPath_final p2)
    have land : pc+2+2*vs.length=pc+2*(v::vs).length := by simp; omega
    rw [land] at path
    refine ⟨z,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans p2 path)) (by simp; omega),?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with eq|tail
      · subst x
        apply Eq.trans (keep _ (by omega) ?_) (Function.update_self ..)
        intro x hx eq
        apply nd.1
        exact List.mem_map.mpr ⟨x,hx,by omega⟩
      · have small := regs x (by simp [tail])
        exact (vals x tail).trans (stable _ (by omega) (by omega))
    · intro j ns off
      exact (keep _ ns (fun x h=>off x (by simp [h]))).trans (stable _ ns (off _ (by simp)))

end ANTLocal.Ch15.SEDLRowPack
