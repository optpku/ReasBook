/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSingle

/-! A retained layer enters compact descent before the next divisibility
test. There is no intermediate list of child matrices or system words. -/
namespace FlatnessBits.LayerFeed
open LiftPath BranchSearch LayerImages BranchTape
open LayerBatch (Record collect)
open LayerFrontier (visit)
variable {m n : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (g : ℕ)

def scan : List ℤ → Job (Queue (n + 1))
  | [] => some ([],0)
  | j :: js => feed (LayerGuard.test g j) fun ok ↦
      if ok then feed (descend c A b j) fun a ↦ image (prepend a) (scan js)
      else scan js

theorem collect_next (j : ℤ) (js : List ℤ) :
    collect c A b g (j :: js) = feed (DividesWord.run g j) fun ok ↦
      if ok then feed (LayerOutput.run c A b j) fun y ↦
        image (List.cons (j,y)) (collect c A b g js)
      else collect c A b g js := by
  rw [LayerBatch.collect]
  rcases DividesWord.run g j with _|⟨ok,u⟩
  · rfl
  cases ok
  · simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte,feed]
    rcases collect c A b g js with _|⟨ys,w⟩ <;> rfl
  simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte,feed]
  rcases LayerOutput.run c A b j with _|⟨⟨z,xs⟩,v⟩
  · rfl
  simp only [Option.bind_some,pay_add]
  rcases collect c A b g js with _|⟨ys,w⟩ <;> rfl

theorem visit_one (j : ℤ) (y : (Fin (n + 1) → ℤ) × Bits) (rest : Job (List (Record n))) :
    feed (image (List.cons (j,y)) rest) (visit c) =
      feed (restoreChild c y) (fun a ↦ image (prepend a) (feed rest (visit c))) := by
  rw [feed_image, restoreChild, feed_image]
  rcases rest with _|⟨ys,w⟩
  · rcases CompactChild.run n y.2 with _|⟨a,t⟩ <;> rfl
  simp only [feed, Option.bind_some, LayerFrontier.visit, Option.bind_eq_bind]
  rcases CompactChild.run n y.2 with _|⟨a,t⟩
  · rfl
  simp only [Option.bind_some]
  rcases visit c ys with _|⟨rs,u⟩
  · rfl
  simp only [Option.bind_some, pay, image, Option.pure_def, Option.map_some, Nat.add_left_comm]

theorem pass (js : List ℤ) :
    Same (feed (collect c A b g js) (visit c)) (scan c A b g js) := by
  induction js with
  | nil => exact unchanged (some ([],0))
  | cons j js ih =>
    rw [collect_next, assoc, scan]
    apply bind (LayerGuard.compare g j)
    intro ok
    cases ok
    · exact ih
    simp only [↓reduceIte, assoc, visit_one]
    have h := bind (single c A b j) (fun a ↦ map_same (prepend a) ih)
    rw [assoc] at h
    exact h

end FlatnessBits.LayerFeed
