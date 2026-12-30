/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackScan

namespace FlatnessBits.StackLoop
open RationalGrid RoundingSearch
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def stage (k : ℕ) : (Option (Data n) × ℕ) × ℕ :=
  let (xs, t) := ReducedGrid.table n k
  let (r, u) := StackScan.scan A b xs
  (r, t + u)

theorem stage_spec (k : ℕ) :
    (stage A b k).1 = (ReducedLoop.stage A b k).1 ∧
    StackFrames.Compared (ReducedLoop.stage A b k).2 (stage A b k).2 := by
  obtain ⟨hr, hl, hu⟩ := StackScan.simulate A b (ReducedGrid.table n k).1
  simp only [stage, ReducedLoop.stage, hr, StackFrames.Compared]
  exact ⟨True.intro, by omega, by omega⟩

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem next {k : ℕ} (h : k ≤ level A b hi hk)
    (he : (stage A b k).1.1 = none) : k + 1 ≤ level A b hi hk :=
  ReducedLoop.next A b hi hk h (by rw [← (stage_spec A b k).1, he])

def loop (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : stage A b k with
  | ((some p, c), t) => ((p, c), t)
  | ((none, c), t) =>
    let z := loop (k+1) (next A b hi hk h (by rw [he]))
    ((z.1.1, c + z.1.2), t + z.2)
termination_by level A b hi hk - k
decreasing_by
  have := next A b hi hk h (by rw [he])
  omega

theorem simulate (k : ℕ) (h : k ≤ level A b hi hk) :
    (loop A b hi hk k h).1 = (ReducedLoop.loop A b hi hk k h).1 ∧
    StackFrames.Compared (ReducedLoop.loop A b hi hk k h).2 (loop A b hi hk k h).2 := by
  have hs := stage_spec A b k
  rw [loop, ReducedLoop.loop]
  split <;> rename_i he <;> split <;> rename_i hf <;> rw [he, hf] at hs
  · simpa using hs
  · simp at hs
  · simp at hs
  · obtain ⟨heq, lo, ub⟩ := hs
    have hc := congrArg Prod.snd heq
    have step := next A b hi hk h (by rw [he])
    obtain ⟨ih, hl, hu⟩ := simulate (k+1) step
    dsimp only at hc lo ub ⊢
    rw [ih]
    refine ⟨Prod.ext rfl (congrArg (fun j ↦ j + _) hc), Nat.add_le_add lo hl, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add ub hu
termination_by level A b hi hk - k
decreasing_by omega

def search : Option (Data n × ℕ) × ℕ :=
  let g := ReducedDomain.gate A b
  if h : g.1 then
    let hd := (DomainTest.check_iff A b).mp (by simpa only [g, ReducedDomain.gate_spec] using h)
    let (v, t) := loop A b hd.1 hd.2 0 (Nat.zero_le _)
    (some v, g.2 + t)
  else (none, g.2)

theorem same :
    (search A b).1 = (NormalizedSearch.search A b).1 ∧
    StackFrames.Compared (NormalizedSearch.search A b).2 (search A b).2 := by
  simp only [search, NormalizedSearch.search]
  split
  · rename_i h
    have hd := (DomainTest.check_iff A b).mp (by simpa only [ReducedDomain.gate_spec] using h)
    obtain ⟨he, hl, hu⟩ := simulate A b hd.1 hd.2 0 (Nat.zero_le _)
    exact ⟨congrArg some he, Nat.add_le_add_left hl _, by omega⟩
  · exact ⟨rfl, le_rfl, by omega⟩

end FlatnessBits.StackLoop
