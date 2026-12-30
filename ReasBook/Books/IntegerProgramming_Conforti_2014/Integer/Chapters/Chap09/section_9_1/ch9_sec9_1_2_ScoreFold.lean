/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScoreSelect

namespace FlatnessBits.ScoreFold
open Binary BitRoutine RowProduct ScoreSelect RowLoop
attribute [local irreducible] body
variable {α : Type} (a : α → Bits) (v : α → ℚ) {f : BitRoutine}

theorem length (x : α) (xs : List α) :
    (items a (x::xs)).length = 2 * (a x).length + 1 + (items a xs).length := by
  change (frame (a x) ++ items a xs).length = _
  rw [List.length_append,SystemFrames.frame_length]

theorem count (xs : List α) : xs.length ≤ (items a xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => rw [length,List.length_cons]; omega

theorem path (h : ∀ t, f.Emits (a t) (rational (v t))) (x : α) (xs : List α) (w : ℕ)
    (hw : (items a (x::xs)).length ≤ w) :
    ∃ z ∈ x::xs, (∀ r ∈ x::xs, v r ≤ v z) ∧
      Path (body f) w xs.length (items a (x::xs)) (items a [z]) ∧ (items a [z]).length ≤ w := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp,by simp,RowLoop.zero _ _ _,hw⟩
  | cons y ys ih =>
    have hm : better v x y = x ∨ better v x y = y := by unfold better; split <;> simp
    have hle : (items a (better v x y::ys)).length ≤ w := by
      rw [length,length] at hw
      rw [length]
      rcases hm with e | e <;> rw [e] <;> omega
    obtain ⟨z,hz,hmax,hp,hl⟩ := ih (better v x y) hle
    refine ⟨z,?_,?_,?_,hl⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · simp only [List.mem_cons]
        tauto
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
    · have ht := hmax _ List.mem_cons_self
      have hb : v x ≤ v (better v x y) ∧ v y ≤ v (better v x y) := by
        unfold better
        split
        · exact ⟨le_of_lt (by assumption),le_rfl⟩
        · exact ⟨le_rfl,le_of_not_gt (by assumption)⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb.1.trans ht
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb.2.trans ht
      exact hmax _ (List.mem_cons_of_mem _ hr)
    · rw [List.length_cons,Nat.add_comm]
      exact RowLoop.join (one (sent a v h x y ys) hw) hp

theorem output (h : ∀ t, f.Emits (a t) (rational (v t))) (xs : List α) (hn : xs ≠ []) :
    ∃ z ∈ xs, (∀ r ∈ xs, v r ≤ v z) ∧
      (machine (body f)).Emits (items a xs) (frame (a z)) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨z,hz,hmax,hp,hl⟩ := path a v h x xs (width (items a (x::xs)).length)
      (by unfold width; omega)
    have hc := count a (x::xs)
    rw [List.length_cons] at hc
    exact ⟨z,hz,hmax,commit hp (by omega) hl (closed a f _)⟩

end FlatnessBits.ScoreFold
