/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxSegments
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemFrames

/-! Given a framed matrix and right hand side, append k fixed rows
with a common bound. The input contains the old row count and one copy
of the bound. The second header field is carried through unchanged. -/
namespace FlatnessBits.BoxStream
open Binary BoxSegments

def code (k : ℕ) (rows : Bits) : Program :=
  RowCarry.update k (FrameTail.code (FrameTail.code
    (link strip (literal rows (link strip (copies k))))))

def input (m n : ℕ) (A b r : Bits) :=
  natural m ++ (natural n ++ (frame A ++ (frame b ++ r)))

def output (k : ℕ) (rows : Bits) (m n : ℕ) (A b r : Bits) :=
  natural (m + k) ++ (natural n ++ (A ++ (rows ++ (b ++ (List.replicate k r).flatten))))

def rest (k : ℕ) (rows : Bits) (m n : ℕ) (A b r : Bits) :=
  1 + k * (5 * r.length + 2) + (3 * b.length + 1) + rows.length + (3 * A.length + 1)+
    2 * (natural n).length + 2 * (natural (m + k)).length

theorem exact_run (k : ℕ) (rows : Bits) (m n : ℕ) (A b r : Bits) :
    ∃ d, let t := rest k rows m n A b r + d
         run (code k rows) (input m n A b r) t = some (output k rows m n A b r, t) ∧
          d + 6 * RowCarry.ones (m + k) = 11 * k + 6 * RowCarry.ones m := by
  have he := FrameTail.execution (m + k).bits (FrameTail.execution n.bits
    (strip_run A (literal_run rows (strip_run b (copies_run k r)))))
  rw [FrameTail.overhead_length, FrameTail.overhead_length,
    ← FramePair.natural_frame, ← FramePair.natural_frame] at he
  exact RowCarry.execution k m he

theorem repeated (k : ℕ) (r : Bits) :
    (List.replicate k r).flatten.length = k * r.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
      Nat.succ_mul, Nat.add_comm]

def limit (k : ℕ) (rows : Bits) (l : ℕ) :=
  (12 + 5 * k) * l + 20 * k + rows.length + 5

theorem bounds {k m d : ℕ} (rows : Bits) (n : ℕ) (A b r : Bits)
    (hd : d + 6 * RowCarry.ones (m + k) = 11 * k + 6 * RowCarry.ones m) (hr : 0 < r.length) :
    rest k rows m n A b r + d ≤ 20 * (output k rows m n A b r).length ∧
    rest k rows m n A b r + d ≤ limit k rows (input m n A b r).length := by
  have hb := RowCarry.bound hd
  have hg : m.size ≤ (m + k).size := Nat.size_le_size (by omega)
  have hu : (m + k).size ≤ m.size + k := by
    clear hd hb hg
    induction k with
    | zero => simp
    | succ k ih =>
      have h : (m + k + 1).size ≤ (m + k).size + 1 := by
        rw [Nat.size_le, Nat.pow_succ]
        have := Nat.lt_size_self (m + k)
        omega
      change (m + k + 1).size ≤ _
      omega
  have hp : k ≤ k * r.length := by simpa using Nat.mul_le_mul_left k hr
  have hx : r.length ≤ (input m n A b r).length := by
    simp only [input, List.length_append]; omega
  have ht := Nat.mul_le_mul_left k hx
  rw [rest, Nat.mul_add k, Nat.mul_left_comm k 5]
  simp only [limit, Nat.add_mul 12, Nat.mul_assoc 5 k, output, List.length_append, repeated,
    input, SystemFrames.frame_length, natural_length] at ht ⊢
  omega

def write (k : ℕ) (rows xs : Bits) :=
  run (code k rows) xs (limit k rows xs.length)

theorem execution (k : ℕ) (rows : Bits) (m n : ℕ) (A b r : Bits) (hr : 0 < r.length) :
    ∃ t, write k rows (input m n A b r) = some (output k rows m n A b r, t) ∧
      t ≤ 20 * (output k rows m n A b r).length := by
  obtain ⟨d, he, hd⟩ := exact_run k rows m n A b r
  obtain ⟨hb, hl⟩ := bounds rows n A b r hd hr
  exact ⟨_, run_mono he hl, hb⟩

end FlatnessBits.BoxStream
