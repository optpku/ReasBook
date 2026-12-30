/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildRestore

namespace FlatnessBits.ChildChoice
open BitRoutine FieldOps FieldBranch GraphJoin Binary BranchSearch
open DescentJobs (job many)
variable {n m : ℕ}

/-- The specification for the actual compact subproblem input and output. -/
def Solves (n : ℕ) (f : BitRoutine) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    (∃ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
      f.Emits (system A b) (false :: vector z.val)) ∨
    (¬ contains_integral_point (rational_matrix_polyhedron A b) ∧
      f.Emits (system A b) [true])

def First (P : Set (Fin n → ℤ)) (w : Bits) :=
  (w = [] ∧ P = ∅) ∨ ∃ z ∈ P, ∃ t, w = frame (vector z) ++ t

theorem append {P Q : Set (Fin n → ℤ)} {x y : Bits}
    (hx : First P x) (hy : First Q y) : First (P ∪ Q) (x ++ y) := by
  rcases hx with ⟨rfl,rfl⟩ | ⟨z,hz,t,rfl⟩
  · simpa using hy
  · exact .inr ⟨z,Or.inl hz,t ++ y,List.append_assoc _ _ _⟩

theorem combine {α : Type} (R : α → Set (Fin n → ℤ)) (out : α → Bits) (xs : List α)
    (h : ∀ x ∈ xs, First (R x) (out x)) :
    First (⋃ x ∈ xs, R x) (xs.flatMap out) := by
  induction xs with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons x xs ih =>
    have e : (⋃ j ∈ x :: xs, R j) = R x ∪ ⋃ j ∈ xs, R j := by
      ext z
      simp only [Set.mem_iUnion,List.mem_cons,Set.mem_union]
      constructor
      · rintro ⟨i,rfl | h',hz⟩
        · exact .inl hz
        · exact .inr ⟨i,h',hz⟩
      · rintro (hz | ⟨i,h',hz⟩)
        · exact ⟨x,.inl rfl,hz⟩
        · exact ⟨i,.inr h',hz⟩
    rw [e,List.flatMap_cons]
    exact append (h _ List.mem_cons_self) (ih (fun j hj => h _ (List.mem_cons_of_mem x hj)))

def output (f : BitRoutine) (x : Bits) :=
  ((IndexedCode.compute f x).map Prod.fst).getD []

theorem observed {f : BitRoutine} {x y : Bits} (h : f.Emits x y) :
    output f x = y := by
  obtain ⟨_,ht,_,_⟩ := IndexedCode.measured h
  rw [output,ht]
  rfl

def pick := LayerUnpack.inspect.seq (branch (tag true erase) (tag false peek))

theorem chosen {P : Set (Fin n → ℤ)} {w : Bits} (h : First P w) :
    (∃ z ∈ P, pick.Emits w (false :: vector z)) ∨ (P = ∅ ∧ pick.Emits w [true]) := by
  rcases h with ⟨rfl,he⟩ | ⟨z,hz,t,rfl⟩
  · exact .inr ⟨he,chain (LayerUnpack.inspected []) (selected _ _ false (tagged true ⟨1,rfl⟩))⟩
  · refine .inl ⟨z,hz,chain (LayerUnpack.inspected _) ?_⟩
    have e : (!(frame (vector z) ++ t).isEmpty) = true := by cases vector z <;> rfl
    rw [e]
    exact selected _ _ true (tagged false (peeked _ _))

end FlatnessBits.ChildChoice
