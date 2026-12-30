/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerProduct

namespace FlatnessBits.LayerFeed
open LiftPath SystemReader BranchSearch
variable {α β γ : Type} {m n : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

theorem feed_image (x : Job α) (f : α → β) (g : β → Job γ) :
    feed (image f x) g = feed x (fun a ↦ g (f a)) := by
  rcases x with _ | ⟨a,t⟩ <;> rfl

theorem image_feed (x : Job α) (f : α → Job β) (g : β → γ) :
    image g (feed x f) = feed x (fun a ↦ image g (f a)) := by
  rcases x with _ | ⟨a,t⟩
  · rfl
  simp only [feed, Option.bind_some, image, pay, Option.map_map, Function.comp_def]

theorem written_child (j : ℤ) :
    LayerOutput.run c A b j =
    feed (OriginWords.run c j) fun z ↦
      feed (ChildArithmetic.fromOrigin c A b z) fun p ↦
        image (fun xs ↦ (z,xs)) (EmitSystem.run ⟨m,n,p.1,p.2⟩) := by
  unfold LayerOutput.run
  rcases OriginWords.run c j with _|⟨z,t⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, feed]
  rcases ChildArithmetic.fromOrigin c A b z with _|⟨⟨M,r⟩,u⟩
  · rfl
  simp only [Option.bind_some]
  rcases EmitSystem.run ⟨m,n,M,r⟩ with _|⟨xs,w⟩
  · rfl
  rw [pay_add]
  rfl

def descend (j : ℤ) : Job (Answer (n + 1)) :=
  feed (LayerProduct.origin c j) fun z ↦
    feed (ChildArithmetic.fromOrigin c A b z) fun p ↦
      image (LiftPath.push c.D z) (enter ⟨m,n,p.1,p.2⟩)

def restoreChild (y : (Fin (n + 1) → ℤ) × Bits) : Job (Answer (n + 1)) :=
  image (LiftPath.push c.D y.1) (CompactChild.run n y.2)

theorem single (j : ℤ) :
    Same (feed (LayerOutput.run c A b j) (restoreChild c)) (descend c A b j) := by
  rw [written_child, assoc, descend]
  apply bind (LayerProduct.translation c j)
  intro z
  rw [assoc]
  apply bind (unchanged _)
  rintro ⟨M,r⟩
  rw [feed_image]
  have h := map_same (LiftPath.push c.D z) (handoff ⟨m,n,M,r⟩)
  rw [image_feed] at h
  exact h

end FlatnessBits.LayerFeed
