/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateStates

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def rawList := (trajectory A b).flatMap fun S => entries (before A b S)
def roundedList := (trajectory A b).flatMap fun S =>
  entries (step (depth A b) S (normalAt A b S.2))

theorem raw_length :
    (rawList A b).length = (trajectory A b).length * (dim n * (dim n + 1)) := by
  simp [rawList,List.length_flatMap,entries_length,List.map_const',List.sum_replicate]

theorem rounded_entries :
    (rawList A b).map (Rounded.down (digits A b)) = roundedList A b := by
  unfold rawList roundedList digits
  rw [List.map_flatMap]
  simp only [entries_trim,Rounded.step,Central.dimension,before]

theorem sum_tables (xs : List (State (Index n))) {h : ℕ}
    (hx : ∀ S ∈ xs, tableSize (before A b S) ≤ h) :
    ((xs.flatMap fun S => entries (before A b S)).map EncodingSize.rational).sum ≤ xs.length * h := by
  induction xs with
  | nil => simp
  | cons S xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,add_comm _ h]
    exact Nat.add_le_add (hx S List.mem_cons_self) (ih fun T ht => hx T (List.mem_cons_of_mem S ht))

noncomputable def entriesPoly := queryPolynomial * (widthPoly * (widthPoly + 1))

theorem entry_count (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (rawList A b).length ≤ entriesPoly.eval (rational_linear_system_encoding_size A b) := by
  have h := (trajectory_size A b hc).1
  have hk := (Nat.le_add_right _ _).trans h
  rw [raw_length]
  simp only [entriesPoly,eval_mul,eval_add,eval_one]
  exact Nat.mul_le_mul (trajectory_length A b hc) (Nat.mul_le_mul hk (Nat.add_le_add_right hk _))

theorem sum_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    digits U v + ((rawList U v).map EncodingSize.rational).sum ≤
      p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := before_uniform
  refine ⟨widthPoly + queryPolynomial * p,?_⟩
  intro r d U v hc
  rw [eval_add,eval_mul]
  exact Nat.add_le_add ((Nat.le_add_left _ _).trans (trajectory_size U v hc).1)
    ((sum_tables U v _ (hp U v hc)).trans (Nat.mul_le_mul_right _ (trajectory_length U v hc)))

end FlatnessBits.UpdateSize
