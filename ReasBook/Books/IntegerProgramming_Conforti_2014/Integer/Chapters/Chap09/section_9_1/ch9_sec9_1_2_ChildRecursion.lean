/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildStep

namespace FlatnessBits.ChildRecursion
open BitRoutine Polynomial ChildChoice ChildStep
open ChildAnswers (Correct)
open BranchSearch.BoxReduction

theorem zero : Solves 0 DescentExit.decideLeaf := by
  intro m A b _
  have h : ∀ n, Leaf.solver.bound.eval n = DescentExit.decideLeaf.fuel n := by
    intro n
    simp only [Leaf.solver,DescentExit.decideLeaf,eval_add,eval_X,eval_C]
  rcases Leaf.correct A b with ⟨z,hz⟩ | ⟨hn,he⟩
  · exact .inl ⟨z,from_solver rfl h hz⟩
  · exact .inr ⟨hn,from_solver rfl h he⟩

/-- Only the dimension indexes the program. The child tape, answer
selection and affine replay are all handled in the two-stack code. -/
def compact (stage : ℕ → BitRoutine) : ℕ → BitRoutine
  | 0 => DescentExit.decideLeaf
  | n+1 => (stage n).seq (continueWith n (compact stage n))

theorem recursive (stage : ℕ → BitRoutine) (n : ℕ)
    (h : ∀ i < n, Prepares i (stage i)) : Solves n (compact stage n) := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    exact ChildStep.step (h n (Nat.lt_succ_self _))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))

def machine (stage : ℕ → BitRoutine) (n : ℕ) :=
  (BoxProgram.routine n).seq (compact stage n)

theorem result (stage : ℕ → BitRoutine) (n : ℕ)
    (h : ∀ i < n, Prepares i (stage i)) {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ y, (machine stage n).Emits (system A b) y ∧ Correct A b y := by
  have he := BoxProgram.emits A b
  rcases recursive stage n h (matrix A) (boundedRhs A b)
      (BranchSearch.BoxReduction.compact A b (radius A b)) with ⟨z,hz⟩ | ⟨hn,ht⟩
  · exact ⟨_,chain he hz,.inl ⟨⟨z.val,original A b _ z.property⟩,rfl⟩⟩
  · exact ⟨_,chain he ht,.inr ⟨fun hf => hn ((feasible_iff A b).mpr hf),rfl⟩⟩

theorem measured (stage : ℕ → BitRoutine) (n : ℕ)
    (h : ∀ i < n, Prepares i (stage i)) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute (machine stage n) (system A b) = some (y,t) ∧
        Correct A b y ∧ y.length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := BitRoutine.textbook (machine stage n) n
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨y,hy,hr⟩ := result stage n h A b
  obtain ⟨t,he,lt,bt⟩ := hp A b y hy
  exact ⟨y,t,by rw [IndexedCode.compute,IndexedCode.exact_run,he],hr,lt,bt⟩

theorem reduction (stage : ℕ → BitRoutine) (n : ℕ)
    (h : ∀ i < n, Prepares i (stage i)) : LenstraSearch n := by
  obtain ⟨p,hp⟩ := (machine stage n).polynomial
  refine ⟨⟨(machine stage n).code,p⟩,?_⟩
  intro m A b
  obtain ⟨y,hy,hr⟩ := result stage n h A b
  rcases hr with ⟨z,rfl⟩ | ⟨hn,rfl⟩
  · exact .inl ⟨z,to_solver p hp hy⟩
  · exact .inr ⟨hn,to_solver p hp hy⟩

end FlatnessBits.ChildRecursion
