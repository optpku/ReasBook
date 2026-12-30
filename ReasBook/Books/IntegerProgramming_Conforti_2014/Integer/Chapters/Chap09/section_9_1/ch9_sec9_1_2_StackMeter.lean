/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackCharge
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackTick
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackAdd

/-! In addition to the two stacks of the simulated program, a separate
pair holds its binary instruction count. The final natural number records
the joint instruction cost. It is an observation, never a branch input. -/
namespace FlatnessBits.StackMeter
open StackStop StackTick CounterBits
variable {p : Program} {s : Config} {xs ys : Bits} {t f : ℕ}

def walk (p : Program) (s : Config) (h : Stops p s) (x : Bits) (a : ℕ) :
    Option (Bits × Bits × ℕ) :=
  let (y, k) := tick x
  match e : StackStop.next p s with
  | none => if p[s.pc]?.isSome then some (s.written.reverse, y, a + 1 + k) else none
  | some u => walk p u (tail h e) y (a + 1 + k)
termination_by rank h
decreasing_by exact smaller h e

theorem simulate (h : Stops p s) (he : execute p f s = some (ys, t)) (x : Bits) (a : ℕ) :
    ∃ y c, walk p s h x a = some (ys, y, c) ∧ value y = value x + t ∧
      a + 5 * t ≤ c ∧ c + potential y = a + potential x + 9 * t := by
  induction f generalizing s t x a with
  | zero => contradiction
  | succ f ih =>
    have hv := value_incr x
    have hp := deposit x
    rw [walk]
    simp only [exact_tick]
    cases hi : p[s.pc]? with
    | none => simp [execute, hi] at he
    | some i =>
      cases hu : advance s i with
      | none =>
        have hn : StackStop.next p s = none := by simp [StackStop.next, hi, hu]
        simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, hu,
          Option.some.injEq, Prod.mk.injEq] at he
        split
        · refine ⟨incr x, a + 1 + (4 * carries x + 4), ?_, ?_, ?_, ?_⟩
          · simp [he.1]
          all_goals omega
        · rename_i v he'
          rw [hn] at he'
          contradiction
      | some u =>
        have hn : StackStop.next p s = some u := by simp [StackStop.next, hi, hu]
        simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, hu] at he
        obtain ⟨⟨z, r⟩, hr, he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        split
        · rename_i hf
          rw [hn] at hf
          contradiction
        · rename_i v he'
          cases hn.symm.trans he'
          obtain ⟨y, c, hy, hv', hc, hp'⟩ :=
            ih (tail h hn) hr (incr x) (a + 1 + (4 * carries x + 4))
          refine ⟨y, c, hy, ?_, ?_, ?_⟩ <;> omega

def run (p : Program) (x : Bits) (h : Stops p { left := x }) :=
  walk p { left := x } h [] 0

theorem exact_count (h : Stops p { left := xs }) (he : StackStop.run p xs h = some (ys, t)) :
    ∃ y c, run p xs h = some (ys, y, c) ∧ value y = t ∧
      5 * t ≤ c ∧ c + potential y = 9 * t ∧ c ≤ 9 * t := by
  obtain ⟨y, c, hy, hv, hc, hp⟩ := simulate h ((threshold h).mpr ⟨he, le_refl t⟩) [] 0
  simp only [value, potential, Nat.zero_add] at hv hc hp
  exact ⟨y, c, hy, hv, hc, hp, by omega⟩

theorem rejected {d : ℕ} (h : Stops p s) (hw : StackStop.walk p s h d = none) (x : Bits) (a : ℕ) :
    walk p s h x a = none := by
  obtain ⟨n, hn⟩ := show Stops p s from h
  induction n generalizing s x a d with
  | zero => contradiction
  | succ n ih =>
    rw [StackStop.walk] at hw
    rw [walk]
    simp only [exact_tick]
    split
    · rename_i hf
      split at hw
      · split at hw
        · contradiction
        · rename_i he
          simp [he]
      · rename_i v hv
        rw [hf] at hv
        contradiction
    · rename_i u hu
      rw [ends, hu] at hn
      refine ih (d := d + 1) (tail h hu) ?_ _ _ hn
      split at hw
      · rename_i hf
        rw [hu] at hf
        contradiction
      · rename_i v hv
        cases hu.symm.trans hv
        exact hw

theorem projection (p : Program) (x : Bits) (h : Stops p { left := x }) :
    (run p x h).map (fun z ↦ (z.1, value z.2.1)) = StackStop.run p x h := by
  cases he : StackStop.run p x h with
  | none => rw [run, rejected (d := 0) h he]; rfl
  | some z =>
    obtain ⟨y, t⟩ := z
    obtain ⟨b, c, hb, hv, _⟩ := exact_count h he
    simp [hb, hv]

open Binary

def add (x y : Bits) := run FrameAdder.code (frame x ++ y) (StackAdd.halts x y)

theorem add_word (w : ℕ) (x y : ℤ) :
    ∃ b c, add (word w x) (word w y) = some (word w (x + y), b, c) ∧
      value b = FrameAdder.budget w ∧ 5 * FrameAdder.budget w ≤ c ∧
      c + potential b = 9 * FrameAdder.budget w ∧ c ≤ 9 * FrameAdder.budget w := by
  have e := FrameAdder.add_word w x y
  unfold FrameAdder.add at e
  rw [word_length] at e
  exact exact_count _ (agrees _ e)

end FlatnessBits.StackMeter
