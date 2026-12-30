/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowDigits

/-! Structural evaluation of the fixed-width clock and dimension skips.
The comparison is on live wire headers, with no restriction on the tail. -/
namespace FlatnessBits.RowFront
open Binary

def skip : Bits → ℕ → Option (Bits × ℕ)
  | false :: xs, t => some (xs, t + 1)
  | true :: _ :: xs, t => skip xs (t + 2)
  | _, _ => none

theorem skip_frame (bs tail : Bits) (t : ℕ) :
    skip (frame bs ++ tail) t = some (tail, t + 2 * bs.length + 1) := by
  induction bs generalizing t with
  | nil => simp [frame, skip]
  | cons b bs ih =>
    rw [frame, List.cons_append, List.cons_append, skip, ih, List.length_cons]
    congr 2
    omega

def clocks : ℕ → Bits → Bits → ℕ → Option (Bits × Bits × ℕ)
  | 0, xs, acc, t => do
    let (zs, u) ← skip xs t
    let (ys, v) ← skip zs u
    return (acc.reverse, ys, v + 1)
  | w + 1, true :: b :: xs, acc, t => clocks w xs (b :: acc) (t + 3)
  | _, _, _, _ => none

theorem copy (ys a b tail acc : Bits) (t : ℕ) :
    clocks ys.length (frame (ys ++ a) ++ (frame b ++ tail)) acc t =
      some (acc.reverse ++ ys, tail, t + 3 * ys.length + 2 * a.length + 2 * b.length + 3) := by
  induction ys generalizing acc t with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.append_nil, clocks, skip_frame,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 3
    omega
  | cons y ys ih =>
    rw [List.cons_append, frame, List.cons_append, List.cons_append, List.length_cons, clocks,
      ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 3
    omega

def read (w : ℕ) : Bits → Option (Bits × Bits × ℕ)
  | true :: false :: xs => clocks w xs [] 2
  | _ => none

theorem reads (ys : Bits) (m n : ℕ) (tail : Bits) :
    read ys.length (QueuePair.header ys m n ++ tail) =
      some (ys, tail, RowHeader.charge ys m n) := by
  rw [QueuePair.header, QueueHeader.output, List.append_assoc, List.append_assoc, List.singleton_append,
    FramePair.natural_frame, frame, List.cons_append, List.cons_append,
    read, copy]
  simp only [List.reverse_nil, List.nil_append, RowHeader.charge, List.length_cons, Nat.size_eq_bits_len]
  congr 3
  omega

theorem agrees (ys : Bits) (m n : ℕ) (tail : Bits) :
    read ys.length (QueuePair.header ys m n ++ tail) =
      RowHeader.read ys.length (QueuePair.header ys m n ++ tail) := by
  rw [reads, RowHeader.reads]

def unpack (n : ℕ) (ticks xs : Bits) : Option (Bits × QueuePrefix.Rows n × ℕ) := do
  let (ys, z, t) ← read ticks.length xs
  let (a, y, i) ← RowDigits.payload z
  let (b, _, j) ← RowDigits.payload y
  let (s, v) ← RowDigits.read n a b
  return (ys, s, t + i + j + v)

theorem live {ticks ys : Bits} (hw : ys.length = ticks.length)
    (s : SystemReader.Input) (tail : Bits) :
    unpack s.n ticks (QueueLayout.output ys s tail) =
      StreamPrefix.read s.n ticks (QueueLayout.output ys s tail) := by
  rw [← RowDigits.unpack_eq, QueueLayout.output, unpack, RowDigits.unpack, ← hw, agrees]

theorem measured {ticks ys : Bits} (hw : ys.length = ticks.length) (s : SystemReader.Input) :
    ∃ p t, t + s.m.size + s.n.size = p + 4 * s.m + 3 ∧ 2 * t ≤ 3 * p ∧
      ∀ tail, QueuePrefix.read s.n ticks (QueueLayout.output ys s tail) =
          some (ys, QueuePrefix.matrix s, p) ∧
        unpack s.n ticks (QueueLayout.output ys s tail) = some (ys, QueuePrefix.matrix s, t) := by
  obtain ⟨p, t, he, hb, h⟩ := StreamPrefix.measured hw s
  exact ⟨p, t, he, hb, fun tail ↦ ⟨(h tail).1, (live hw s tail).trans (h tail).2⟩⟩

end FlatnessBits.RowFront
