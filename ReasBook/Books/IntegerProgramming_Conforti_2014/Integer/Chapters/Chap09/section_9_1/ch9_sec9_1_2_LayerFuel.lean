/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFirst

namespace FlatnessBits.LayerFuel
variable {p : Program} {x y : Bits} {f t : ℕ}

theorem trim {s : Config} (h : execute p f s = some (y, t)) :
    execute p t s = some (y, t) := by
  induction f generalizing s t with
  | zero => cases h
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute, hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp only [execute, hi, ha, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        simp [execute, hi, ha, h.1]
      | some a =>
        rcases he : execute p f a with _ | ⟨b, c⟩
        · simp [execute, hi, ha, he] at h
        simp only [execute, hi, ha, he, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [execute, hi, ha, ih he]

/-- The reported time is the exact transition between failure and
success for the original program, including its halt instruction. -/
def Exact (p : Program) (x y : Bits) (t : ℕ) :=
  ∀ k, run p x k = if t ≤ k then some (y, t) else none

theorem precise (h : run p x f = some (y, t)) : Exact p x y t := by
  intro k
  split
  · rename_i hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact FlatnessBits.stable (trim h) n
  · rename_i hk
    cases he : run p x k with
    | none => rfl
    | some a =>
      have e := run_unique h he
      subst a
      exact (hk (cost_bounds he).2.1).elim

theorem run_at (h : Exact p x y t) : run p x t = some (y, t) := by
  rw [h, if_pos le_rfl]

theorem unique {z : Bits} {u : ℕ} (h : Exact p x y t) (g : Exact p x z u) :
    y = z ∧ t = u := Prod.mk.inj (run_unique (run_at h) (run_at g))

end FlatnessBits.LayerFuel
