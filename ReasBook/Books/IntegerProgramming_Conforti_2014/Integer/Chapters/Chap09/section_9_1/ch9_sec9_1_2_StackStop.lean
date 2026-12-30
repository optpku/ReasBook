/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! Run to halt or a missing instruction, without computing a fuel bound.
The condition below admits rejection, which is needed for truncated words. -/
namespace FlatnessBits.StackStop

def next (p : Program) (s : Config) : Option Config :=
  p[s.pc]?.bind (advance s)

def ends (p : Program) (s : Config) : ℕ → Bool
  | 0 => false
  | k + 1 => match next p s with
    | none => true
    | some u => ends p u k

def Stops (p : Program) (s : Config) := ∃ k, ends p s k = true

variable {p : Program} {s u : Config}

theorem last (e : next p s = none) : Stops p s :=
  ⟨1, by rw [ends, e]⟩

theorem before (e : next p s = some u) (hu : Stops p u) : Stops p s := by
  obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, by rw [ends, e]; exact hn⟩

theorem tail (h : Stops p s) (e : next p s = some u) : Stops p u := by
  obtain ⟨_ | k, hk⟩ := h
  · contradiction
  rw [ends, e] at hk
  exact ⟨k, hk⟩

noncomputable def rank (h : Stops p s) := Nat.find h

theorem smaller (h : Stops p s) (e : next p s = some u) :
    rank (tail h e) < rank h := by
  have hk : ends p s (rank h) = true := Nat.find_spec h
  cases hm : rank h with
  | zero => simp [hm, ends] at hk
  | succ k =>
    rw [hm, ends, e] at hk
    exact Nat.lt_succ_of_le (Nat.find_min' (tail h e) hk)

def walk (p : Program) (s : Config) (h : Stops p s) (c : ℕ) : Option (Bits × ℕ) :=
  match e : next p s with
  | none => if p[s.pc]?.isSome then some (s.written.reverse, c + 1) else none
  | some u => walk p u (tail h e) (c + 1)
termination_by rank h
decreasing_by exact smaller h e

theorem simulate {f t : ℕ} {y : Bits} (e : execute p f s = some (y, t)) :
    Stops p s ∧ ∀ (h : Stops p s) (c : ℕ), walk p s h c = some (y, c + t) := by
  induction f generalizing s t with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute, hi] at e
    | some i =>
      cases hu : advance s i with
      | none =>
        have hn : next p s = none := by simp [next, hi, hu]
        simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, hu,
          Option.some.injEq, Prod.mk.injEq] at e
        refine ⟨last hn, fun h c ↦ ?_⟩
        rw [walk]
        split
        · simp [hi, e.1, e.2]
        · rename_i v hv
          rw [hn] at hv
          contradiction
      | some u =>
        have hn : next p s = some u := by simp [next, hi, hu]
        simp only [execute, hi, Option.bind_eq_bind, Option.bind_some, hu] at e
        obtain ⟨⟨z, r⟩, hr, e⟩ := Option.bind_eq_some_iff.mp e
        cases e
        obtain ⟨hs, hw⟩ := ih hr
        refine ⟨before hn hs, fun h c ↦ ?_⟩
        rw [walk]
        split
        · rename_i hf
          rw [hn] at hf
          contradiction
        · rename_i v hv
          cases hn.symm.trans hv
          rw [hw, Nat.add_assoc, Nat.add_comm 1]

def run (p : Program) (xs : Bits) (h : Stops p { left := xs }) := walk p { left := xs } h 0

theorem agrees {xs ys : Bits} {f t : ℕ} (h : Stops p { left := xs })
    (he : FlatnessBits.run p xs f = some (ys, t)) : run p xs h = some (ys, t) := by
  simpa only [run, Nat.zero_add] using (simulate he).2 h 0

end FlatnessBits.StackStop
