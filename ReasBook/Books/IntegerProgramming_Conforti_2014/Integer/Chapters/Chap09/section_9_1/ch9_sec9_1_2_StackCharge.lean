/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackStop

/-! The measured instruction count gives the exact threshold for success
in the bounded semantics, including the final halt instruction. -/
namespace FlatnessBits.StackStop
variable {p : Program} {s : Config} {xs ys : Bits} {c t f : ℕ}

theorem replay (h : Stops p s) (hw : walk p s h c = some (ys, t)) :
    ∃ k, t = c + k ∧ execute p k s = some (ys, k) := by
  obtain ⟨n, hn⟩ := show Stops p s from h
  induction n generalizing s c with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at hw
    cases hi : p[s.pc]? with
    | none =>
      have hf : next p s = none := by simp [next, hi]
      split at hw
      · simp [hi] at hw
      · rename_i v he
        rw [hf] at he
        contradiction
    | some i =>
      cases hu : advance s i with
      | none =>
        have hf : next p s = none := by simp [next, hi, hu]
        split at hw
        · simp only [hi, Option.isSome_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
          exact ⟨1, hw.2.symm, by simp [execute, hi, hu, hw.1]⟩
        · rename_i v he
          rw [hf] at he
          contradiction
      | some v =>
        have hf : next p s = some v := by simp [next, hi, hu]
        rw [ends, hf] at hn
        split at hw
        · rename_i he
          rw [hf] at he
          contradiction
        · rename_i u he
          cases hf.symm.trans he
          obtain ⟨k, ht, hk⟩ := ih (tail h hf) hw hn
          exact ⟨k + 1, by omega, by simp [execute, hi, hu, hk]⟩

theorem threshold (h : Stops p { left := xs }) :
    FlatnessBits.run p xs f = some (ys, t) ↔ run p xs h = some (ys, t) ∧ t ≤ f := by
  refine ⟨fun e ↦ ⟨agrees h e, (cost_bounds e).2.1⟩, ?_⟩
  rintro ⟨hw, htf⟩
  obtain ⟨k, hk, he⟩ := replay h (c := 0) hw
  rw [Nat.zero_add] at hk
  subst k
  simpa only [Nat.add_sub_of_le htf] using stable he (f - t)

theorem rejection (h : Stops p { left := xs }) :
    run p xs h = none ↔ ∀ n, FlatnessBits.run p xs n = none := by
  constructor
  · intro hr n
    cases he : FlatnessBits.run p xs n with
    | none => rfl
    | some x =>
      obtain ⟨z, k⟩ := x
      rw [agrees h he] at hr
      contradiction
  · intro hr
    cases hw : run p xs h with
    | none => rfl
    | some x =>
      obtain ⟨z, k⟩ := x
      have he := (threshold h).mpr ⟨hw, le_refl k⟩
      rw [hr] at he
      contradiction

end FlatnessBits.StackStop
