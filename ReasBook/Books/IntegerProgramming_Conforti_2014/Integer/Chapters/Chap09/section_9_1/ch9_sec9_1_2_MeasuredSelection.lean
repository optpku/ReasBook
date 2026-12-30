/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClearRow
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeasuredLevel

/-! In the singleton projection branch the direction, level and decision
are all produced by the executed routines. Their combined subtotal is
bounded in terms of the original system, uniformly in its number of rows. -/
namespace FlatnessBits.MeasuredSelection
open Polynomial BranchSearch

def run (n : ℕ) (r : Fin (n + 1) → ℚ) (xs : Bits) :
    Option (((Fin (n + 1) → ℤ) × ℚ × Option ℤ) × ℕ) := do
  let (d, t) ← ClearRow.run r
  let ((l, a), u) ← MeasuredLevel.read n d xs
  return ((d, l, a), t + u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by
  rw [h]
  exact e

theorem selected (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (i : Fin m),
    scan A b = some i → ∃ l t,
      run n (A i) (system A b) =
        some ((FixedProjection.direction A i, l,
          FixedLayer.level (FixedProjection.direction A i) l), t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧
      FixedProjection.direction A i ≠ 0 ∧
      Projection.extrema A b (FixedProjection.direction A i) = some (l, l) := by
  obtain ⟨p, hp⟩ := MeasuredLevel.selected n
  refine ⟨ClearRow.budget + p, ?_⟩
  intro m A b i hi
  obtain ⟨l, u, hu, bu, hd, he⟩ := hp A b i hi
  obtain ⟨t, ht, hb⟩ := ClearRow.execution (A i)
  change ClearRow.run (A i) = some (FixedProjection.direction A i, t) at ht
  refine ⟨l, t + u, ?_, ?_, hd, he⟩
  · rw [run]
    refine feed ht ?_
    exact feed hu rfl
  · have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [eval_add]
    have hh : EncodingSize.rationalVector (A i) ≤ rational_linear_system_encoding_size A b :=
      hr.trans (Nat.le_add_right _ _)
    exact Nat.add_le_add (hb.trans (evalMono ClearRow.budget hh)) bu

end FlatnessBits.MeasuredSelection
