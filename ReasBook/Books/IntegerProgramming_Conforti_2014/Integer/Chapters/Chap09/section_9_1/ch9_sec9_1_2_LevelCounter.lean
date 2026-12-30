/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Levels

/-! Iterate through a closed interval of integers. The difference of the endpoints
is only a termination measure. The executed test, including the final failed
comparison, determines the number of iterations. -/
namespace FlatnessBits.LevelCounter

def span (a b : ℤ) := (b - a + 1).toNat

def sequence (a b : ℤ) := (List.range (span a b)).map fun i : ℕ ↦ a + (i : ℤ)

theorem cons (a b : ℤ) (h : a ≤ b) :
    sequence a b = a :: sequence (a + 1) b := by
  have e : span a b = span (a+1) b + 1 := by unfold span; omega
  rw [sequence, e, List.range_succ_eq_map, List.map_cons, List.map_map, sequence]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.cast_succ]
  omega

structure Counter where
  next : ℤ → ℤ → Option (Option ℤ × ℕ)
  follows : ∀ {a b j : ℤ} {t : ℕ}, next a b = some (some j, t) → a ≤ b ∧ j = a + 1

def loop (c : Counter) (a b : ℤ) : Option (List ℤ × ℕ) :=
  match _h : c.next a b with
  | none => none
  | some (none, t) => some ([], t)
  | some (some j, t) => do
      let (ys, u) ← loop c j b
      return (a :: ys, t + u)
termination_by span a b
decreasing_by
  obtain ⟨ha, hj⟩ := c.follows _h
  unfold span
  omega

theorem bounded (c : Counter) (a b : ℤ) (fuel : ℕ)
    (h : ∀ j, a ≤ j → j ≤ max a (b + 1) →
      ∃ t, c.next j b = some ((if j ≤ b then some (j + 1) else none), t) ∧ t ≤ fuel) :
    ∃ t, loop c a b = some (sequence a b, t) ∧ t ≤ (span a b + 1) * fuel := by
  obtain ⟨t, ht, bt⟩ := h a le_rfl (le_max_left _ _)
  by_cases hab : a ≤ b
  · rw [if_pos hab] at ht
    obtain ⟨u, hu, bu⟩ := bounded c (a+1) b fuel
      (fun j hj hk ↦ h j (by omega) (by omega))
    refine ⟨t + u, ?_, ?_⟩
    · rw [loop, cons a b hab]
      split
      · rename_i h'; simp [ht] at h'
      · rename_i _ h'; simp [ht] at h'
      · rename_i j v h'
        rw [ht] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        simp [hu]
    · have e : span a b = span (a+1) b + 1 := by unfold span; omega
      rw [e, Nat.succ_mul]
      omega
  · rw [if_neg hab] at ht
    have e : span a b = 0 := by unfold span; omega
    refine ⟨t, ?_, by simpa [e] using bt⟩
    rw [loop]
    split
    · rename_i h'; simp [ht] at h'
    · rename_i _ h'
      rw [ht] at h'
      simp_all [sequence]
    · rename_i _ _ h'; simp [ht] at h'
termination_by span a b
decreasing_by unfold span; omega

end FlatnessBits.LevelCounter
