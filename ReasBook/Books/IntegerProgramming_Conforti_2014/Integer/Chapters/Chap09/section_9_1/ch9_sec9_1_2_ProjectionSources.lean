/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionPairs

/-! Ordered source indices and coefficient recovery for the row selection mask. -/
namespace FlatnessBits.ProjectionSources
open ProjectionPairs
variable {m n : ℕ}

def left : Projection.Index m → Fin m
  | .inl (i, _) => i
  | .inr i => i

def right : Projection.Index m → Fin m
  | .inl (_, j) => j
  | .inr i => i

private theorem left_product (xs ys : List (Fin m)) :
    ((xs ×ˢ ys).map Sum.inl).map left = xs.flatMap (fun i ↦ List.replicate ys.length i) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.product_cons, List.map_append, List.map_append, ih, List.flatMap_cons]
    simp [Function.comp_def,left]

private theorem right_product (xs ys : List (Fin m)) :
    ((xs ×ˢ ys).map Sum.inl).map right = (List.replicate xs.length ys).flatten := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.product_cons, List.map_append, List.map_append, ih, List.length_cons,
      List.replicate_succ, List.flatten_cons]
    simp [Function.comp_def,right]

theorem left_candidates (m : ℕ) :
    (candidates m).map left =
      (List.finRange m).flatMap (fun i ↦ List.replicate m i) ++ List.finRange m := by
  rw [candidates, List.map_append, left_product, List.length_finRange]
  simp [Function.comp_def,left]

theorem right_candidates (m : ℕ) :
    (candidates m).map right =
      (List.replicate m (List.finRange m)).flatten ++ List.finRange m := by
  rw [candidates, List.map_append, right_product, List.length_finRange]
  simp [Function.comp_def,right]

theorem keep_map {α β : Type} (bs : Bits) (f : α → β) (xs : List α) :
    keep bs (xs.map f) = (keep bs xs).map f := by
  induction bs generalizing xs with
  | nil => cases xs <;> rfl
  | cons b bs ih =>
    cases xs with
    | nil => rfl
    | cons x xs => cases b <;> simp [keep, ih]

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ)

theorem selected {α : Type} (f : Projection.Index m → α) :
    keep (bits A) ((candidates m).map f) = (Projection.rows A).map f := by
  rw [keep_map, bits, ProjectionPairs.execution]

theorem left_values {α : Type} (f : Fin m → α) :
    keep (bits A) (((List.finRange m).flatMap (fun i ↦ List.replicate m i) ++
      List.finRange m).map f) = (Projection.rows A).map (f ∘ left) := by
  rw [← left_candidates, List.map_map, selected]

theorem right_values {α : Type} (f : Fin m → α) :
    keep (bits A) (((List.replicate m (List.finRange m)).flatten ++ List.finRange m).map f) =
      (Projection.rows A).map (f ∘ right) := by
  rw [← right_candidates, List.map_map, selected]

/-- A singleton is distinguished from a pair even if both source indices coincide. -/
def combine (v : Fin m → ℚ) (r : Projection.Index m) : ℚ :=
  if r.isLeft then A (left r) (Fin.last n) * v (right r) -
      A (right r) (Fin.last n) * v (left r)
  else v (left r)

theorem combine_eq (v : Fin m → ℚ) (r : Projection.Index m) :
    combine A v r = Projection.combine A v r := by
  rcases r with ⟨i,j⟩ | i <;> rfl

theorem execution (v : Fin m → ℚ) :
    keep (bits A) ((candidates m).map (combine A v)) =
      (Projection.rows A).map (Projection.combine A v) := by
  rw [selected, funext (combine_eq A v)]

end FlatnessBits.ProjectionSources
