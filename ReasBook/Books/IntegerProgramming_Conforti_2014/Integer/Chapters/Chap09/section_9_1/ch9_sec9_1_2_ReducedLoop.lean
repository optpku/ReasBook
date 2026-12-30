/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedGrid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedScale

/-! Execute the tables and scaled tests with word reduction. The success
level occurs only in proofs. A failed stage retains its entire subtotal. -/
namespace FlatnessBits.ReducedLoop
open RationalGrid RoundingSearch ReductionBudget
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def stage (k : ℕ) : (Option (Data n) × ℕ) × ℕ :=
  let (xs,t) := ReducedGrid.table n k
  let (r,u) := ReducedScan.scan A b xs
  (r,t+u)

theorem stage_spec (k : ℕ) :
    (stage A b k).1 = (ScaledLoop.stage A b k).1 ∧
    Covers (stage A b k).2 (ScaledLoop.stage A b k).2 := by
  obtain ⟨hx,ht⟩ := ReducedGrid.simulate n k
  obtain ⟨hr,hu⟩ := ReducedScan.simulate A b (ScaledLoop.table n k).1
  simp only [stage,ScaledLoop.stage,hx,hr,true_and]
  exact plus ht hu

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem next {k : ℕ} (h : k ≤ level A b hi hk)
    (he : (stage A b k).1.1 = none) : k+1 ≤ level A b hi hk :=
  ScaledLoop.next A b hi hk h (by rw [← (stage_spec A b k).1,he])

def loop (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : stage A b k with
  | ((some p,c),t) => ((p,c),t)
  | ((none,c),t) =>
    let z := loop (k+1) (next A b hi hk h (by rw [he]))
    ((z.1.1,c+z.1.2),t+z.2)
termination_by level A b hi hk - k
decreasing_by
  have := next A b hi hk h (by rw [he])
  omega

theorem simulate (k : ℕ) (h : k ≤ level A b hi hk) :
    (loop A b hi hk k h).1 = (ScaledLoop.loop A b hi hk k h).1 ∧
    Covers (loop A b hi hk k h).2 (ScaledLoop.loop A b hi hk k h).2 := by
  have hs := stage_spec A b k
  rw [loop, ScaledLoop.loop]
  split <;> rename_i he <;> split <;> rename_i hf <;>
    rw [he,hf] at hs
  · simpa using hs
  · simp at hs
  · simp at hs
  · obtain ⟨heq,ht⟩ := hs
    have hc := congrArg Prod.snd heq
    have step := next A b hi hk h (by rw [he])
    obtain ⟨ih,ih'⟩ := simulate (k+1) step
    refine ⟨?_,plus ht ih'⟩
    dsimp only at hc ⊢
    rw [ih]
    exact Prod.ext rfl (congrArg (fun j ↦ j + _) hc)
termination_by level A b hi hk - k
decreasing_by omega

end FlatnessBits.ReducedLoop
