/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair

/-! Update just the row count on the input stack. Each carry moves one
marker to the right and restores one zero digit. Accounting for the
change in the number of ones gives a telescoping cost for many updates.
No instruction scans the suffix or emits an intermediate header. -/
namespace FlatnessBits.RowCarry
open Binary ProgramChain

def block : Program :=
  [.pop false 1 1 4, .push false false 2, .push false true 3, .push false true 6,
   .pop false 1 2 5, .push true true 0, .pop true 9 7 7, .push false false 8,
   .push false true 6]

def inc (p : Program) := block ++ p.map (shift block.length)

def zeros : ℕ → Bits → Bits
  | 0, xs => xs
  | k + 1, xs => zeros k (true :: false :: xs)

private theorem restore (p : Program) (k : ℕ) (xs : Bits) :
    Steps (inc p) ⟨6, xs, List.replicate k true, []⟩ ⟨9, zeros k xs, [], []⟩ (3 * k + 1) := by
  induction k generalizing xs with
  | zero => exact step (i := .pop true 9 7 7) rfl rfl stop
  | succ k ih =>
    rw [List.replicate_succ, zeros, show 3 * (k + 1) + 1 = 3 * k + 1 + 3 by omega]
    refine step (i := .pop true 9 7 7) rfl rfl ?_
    refine step (i := .push false false 8) rfl rfl ?_
    exact step (i := .push false true 6) rfl rfl (ih _)

def ones (m : ℕ) := m.bits.count true

private theorem carry (p : Program) (m k : ℕ) (tail : Bits) :
    ∃ d, Steps (inc p) ⟨0, frame m.bits ++ tail, List.replicate k true, []⟩
        ⟨9, zeros k (frame (m + 1).bits ++ tail), [], []⟩ d ∧
      d + 6 * ones (m + 1) = 11 + 6 * ones m + 3 * k := by
  induction m using Nat.binaryRec' generalizing k with
  | zero =>
    refine ⟨3 * k + 1 + 4, ?_, by simp [ones, Nat.one_bits]; omega⟩
    rw [Nat.one_bits]
    refine step (i := .pop false 1 1 4) rfl rfl ?_
    refine step (i := .push false false 2) rfl rfl ?_
    refine step (i := .push false true 3) rfl rfl ?_
    exact step (i := .push false true 6) rfl rfl (restore p k _)
  | bit b m h ih =>
    unfold ones at *
    rw [Nat.bits_append_bit _ _ h]
    cases b
    · rw [show Nat.bit false m + 1 = 2 * m + 1 by simp [Nat.bit], Nat.bit1_bits]
      refine ⟨3 * k + 1 + 4, ?_, by simp; omega⟩
      refine step (i := .pop false 1 1 4) rfl rfl ?_
      refine step (i := .pop false 1 2 5) rfl rfl ?_
      refine step (i := .push false true 3) rfl rfl ?_
      exact step (i := .push false true 6) rfl rfl (restore p k _)
    · rw [show Nat.bit true m + 1 = Nat.bit false (m + 1) by simp [Nat.bit]; omega,
        Nat.bits_append_bit _ _ (by simp)]
      obtain ⟨d, hd, he⟩ := ih (k + 1)
      rw [List.replicate_succ, zeros] at hd
      refine ⟨d + 3, ?_, by simp; omega⟩
      refine step (i := .pop false 1 1 4) rfl rfl ?_
      refine step (i := .pop false 1 2 5) rfl rfl ?_
      exact step (i := .push true true 0) rfl rfl hd

def update : ℕ → Program → Program
  | 0, p => p
  | k + 1, p => inc (update k p)

theorem execution (k m : ℕ) {p : Program} {tail out : Bits} {f t : ℕ}
    (h : run p (natural (m + k) ++ tail) f = some (out, t)) :
    ∃ d, run (update k p) (natural m ++ tail) (f + d) = some (out, t + d) ∧
      d + 6 * ones (m + k) = 11 * k + 6 * ones m := by
  induction k generalizing m with
  | zero => exact ⟨0, h, by simp⟩
  | succ k ih =>
    rw [show m + (k + 1) = m + 1 + k by omega] at h ⊢
    obtain ⟨a, ha, ea⟩ := ih (m + 1) h
    obtain ⟨b, hb, eb⟩ := carry (update k p) m 0 tail
    refine ⟨a + b, ?_, by omega⟩
    rw [FramePair.natural_frame] at ha ⊢
    rw [update, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hb ((relocated block (update k p) _ _).trans ha)

theorem bound {m k d : ℕ} (h : d + 6 * ones (m + k) = 11 * k + 6 * ones m) :
    d ≤ 11 * k + 6 * m.size := by
  have ht : ones m ≤ m.size := by
    rw [← Nat.size_eq_bits_len]
    exact List.count_le_length
  omega

end FlatnessBits.RowCarry
