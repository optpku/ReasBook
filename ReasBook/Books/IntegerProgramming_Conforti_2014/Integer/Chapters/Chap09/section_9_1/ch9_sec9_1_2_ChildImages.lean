/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildChoice

namespace FlatnessBits.ChildImages
open Binary BitRoutine BranchSearch ChildChoice
open DescentJobs (many job)
open LayerPartition (image)
open ChildRestore (one)
variable {n m : ℕ} {f : BitRoutine}

def reply (f : BitRoutine) (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) (j : ℤ) := output (one n f) (job c A b j)

theorem single (hf : Solves n f) (c : Cut n)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ)
    (hc : IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b j))) :
    (one n f).Emits (job c A b j) (reply f c A b j) ∧
      First (image c A b j) (reply f c A b j) := by
  rcases hf _ _ hc with ⟨z,hz⟩ | ⟨hn,he⟩
  · have h : (one n f).Emits (job c A b j) (frame (vector (restore c.D (c.origin j) z.val))) :=
      ChildRestore.yes _ _ _ hz
    rw [reply,observed h]
    exact ⟨h,.inr ⟨_,⟨z.val,z.property,rfl⟩,[],(List.append_nil _).symm⟩⟩
  · have h : (one n f).Emits (job c A b j) [] :=
      ChildRestore.no n _ he
    rw [reply,observed h]
    refine ⟨h,.inl ⟨rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hn (contains_integral_point_iff.mpr ⟨z,hz⟩)

def batch (n : ℕ) (f : BitRoutine) := many (one n f)

theorem all (hf : Solves n f) (c : Cut n)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (js : List ℤ)
    (hc : ∀ j ∈ js, IsCompact (rational_matrix_polyhedron (c.childA A) (c.childb A b j))) :
    ∃ w, (batch n f).Emits (js.flatMap (frame ∘ job c A b)) w ∧
      First (⋃ j ∈ js, image c A b j) w := by
  have h := fun j hj => single hf c A b j (hc j hj)
  exact ⟨_,DescentJobs.traverse (job c A b) (reply f c A b) js (fun j hj => (h j hj).1),
    combine _ _ js (fun j hj => (h j hj).2)⟩

theorem covered (hf : Solves n f) (A : Matrix (Fin m) (Fin (n+1)) ℚ)
    (b : Fin m → ℚ) {d : Fin (n+1) → ℤ} {xs : Bits}
    (h : LayerWireCover.Cover A b d xs) :
    ∃ w, (batch n f).Emits xs w ∧ First (points A b) w := by
  rcases h with ⟨rfl,he⟩ | ⟨c,_,_,rfl,_,_,hc,hu,_⟩
  · exact ⟨[],DescentJobs.traverse (f := one n f) (fun _ : Unit => [])
      (fun _ => []) [] (by simp),.inl ⟨rfl,he⟩⟩
  · rw [← hu]
    exact all hf c A b _ hc

end FlatnessBits.ChildImages
