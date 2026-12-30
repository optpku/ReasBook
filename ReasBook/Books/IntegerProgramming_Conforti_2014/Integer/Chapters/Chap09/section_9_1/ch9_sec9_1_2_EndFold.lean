/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndOrder

namespace FlatnessBits.EndFold
open Binary IntegerRows EndRows EndChoice EndOrder ScaledInequality EndTape
open RowLoop
attribute [local irreducible] body
variable {u : Bool}

theorem length (x : Row 1) (xs : List (Row 1)) :
    (tape (x::xs)).length = 2*(fields x).length + 1 + (tape xs).length := by
  change (frame (fields x) ++ tape xs).length = _
  rw [List.length_append,SystemFrames.frame_length]

theorem count (xs : List (Row 1)) : xs.length ≤ (tape xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => rw [length,List.length_cons]; omega

theorem path (x : Row 1) (xs : List (Row 1)) (w : ℕ)
    (hw : (tape (x::xs)).length ≤ w) (hs : ∀ r ∈ x::xs, sign u r) :
    ∃ z ∈ x::xs, (∀ r ∈ x::xs, score u r ≤ score u z) ∧
      Path (body u) w xs.length (tape (x::xs)) (tape [z]) ∧ (tape [z]).length ≤ w := by
  induction xs generalizing x with
  | nil =>
    exact ⟨x,by simp,by simp,RowLoop.zero _ _ _,hw⟩
  | cons y ys ih =>
    have he := member u x y
    have hsub : ∀ r ∈ pick u x y::ys, r ∈ x::y::ys := by
      intro r hr
      simp only [List.mem_cons] at *
      rcases hr with rfl | hr
      · exact he.imp_right Or.inl
      · exact .inr (.inr hr)
    have hle : (tape (pick u x y::ys)).length ≤ w := by
      rw [length,length] at hw
      rw [length]
      rcases he with h | h <;> rw [h] <;> omega
    obtain ⟨z,hz,hmax,hp,hl⟩ := ih (pick u x y) hle (fun r hr => hs r (hsub r hr))
    refine ⟨z,hsub _ hz,?_,?_,hl⟩
    · have h := best (hs x (by simp)) (hs y (by simp))
      have htop := hmax _ List.mem_cons_self
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.1.trans htop
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h.2.trans htop
      exact hmax _ (List.mem_cons_of_mem _ hr)
    · rw [List.length_cons,Nat.add_comm]
      exact RowLoop.join (one (sent _ _ _ _) hw) hp

theorem output (xs : List (Row 1)) (hn : xs ≠ []) (hs : ∀ r ∈ xs, sign u r) :
    ∃ z ∈ xs, (∀ r ∈ xs, score u r ≤ score u z) ∧
      (machine (body u)).Emits (tape xs) (frame (fields z)) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨z,hz,hmax,hp,hl⟩ := path x xs (width (tape (x::xs)).length)
      (by unfold width; omega) hs
    have hc := count (x::xs)
    rw [List.length_cons] at hc
    exact ⟨z,hz,hmax,commit hp (by omega) hl (closed _ _)⟩

end FlatnessBits.EndFold
