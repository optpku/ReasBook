/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerPass

namespace FlatnessBits.LayerFeed
open BranchSearch BranchTape
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
variable (d : Fin (n + 1) → ℤ) (l u : ℚ)

def batch :=
  feed (RowTransform.cut d l u) fun c ↦
    feed (RowGcd.run d) fun g ↦
      feed (MeasuredLevels.run l u) (scan c A b g)

theorem unpack :
    LayerBatch.run A b d l u =
    feed (RowTransform.cut d l u) fun c ↦
      feed (RowGcd.run d) fun g ↦
        feed (MeasuredLevels.run l u) fun js ↦
          image (Prod.mk c) (LayerBatch.collect c A b g js) := by
  unfold LayerBatch.run
  rcases RowTransform.cut d l u with _|⟨c,t⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some,feed]
  rcases RowGcd.run d with _|⟨g,v⟩
  · rfl
  simp only [Option.bind_some]
  rcases MeasuredLevels.run l u with _|⟨js,e⟩
  · rfl
  simp only [Option.bind_some,pay_add]
  rcases LayerBatch.collect c A b g js with _|⟨ys,w⟩
  · rfl
  simp only [Option.bind_some, Option.pure_def, image, pay, Option.map_some]
  rw [Nat.add_right_comm (t+v) w e, Nat.add_assoc t v e]

theorem all_levels :
    Same (feed (LayerBatch.run A b d l u) (fun r ↦ LayerFrontier.run (some r)))
      (batch A b d l u) := by
  rw [unpack, assoc, batch]
  apply bind (unchanged _)
  intro c
  rw [assoc]
  apply bind (unchanged _)
  intro g
  rw [assoc]
  apply bind (unchanged _)
  intro js
  rw [feed_image]
  exact pass c A b g js

def branch : Option (ℚ × ℚ) → Job (Queue (n + 1))
  | none => some ([],0)
  | some (p,q) => batch A b d p q

def openLevels : Option (ℚ × ℚ) → Job (ProjectedLayers.Result n)
  | none => some (none,0)
  | some (p,q) => image some (LayerBatch.run A b d p q)

theorem unfold_levels (xs : Bits) :
    PlainProject.consume A b d xs =
      feed (DirectionExtrema.run n xs) (openLevels A b d) := by
  unfold PlainProject.consume
  rcases DirectionExtrema.run n xs with _|⟨_|⟨p,q⟩,t⟩
  · rfl
  · simp only [feed, Option.bind_eq_bind, Option.bind_some, openLevels, pay,
      Option.map_some, Option.pure_def, Nat.add_zero]
  simp only [feed, Option.bind_eq_bind, Option.bind_some, openLevels]
  rcases LayerBatch.run A b d p q with _|⟨y,v⟩ <;> rfl

def consume (xs : Bits) := feed (DirectionExtrema.run n xs) (branch A b d)

theorem all_inputs (xs : Bits) :
    Same (feed (PlainProject.consume A b d xs) LayerFrontier.run) (consume A b d xs) := by
  rw [unfold_levels, assoc, consume]
  apply bind (unchanged _)
  rintro (_|⟨p,q⟩)
  · exact unchanged (some ([],0))
  rw [openLevels,feed_image]
  exact all_levels A b d p q

end FlatnessBits.LayerFeed
