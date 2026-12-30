/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorBalance

/-! Copy the fixed-width clock directly from a live wire. Skip the row
digits and column frame without materializing either number. The right
hand side, not the number of matrix entries, drives the row reader. -/
namespace FlatnessBits.RowHeader
open Binary ProgramChain ReadDigits QueueFront

def skip : Program :=
  [.pop false 5 2 1, .pop false 5 0 0, .pop false 5 4 3, .pop false 5 2 2, .halt]

def bit : Program :=
  [.pop false 0 0 1, .pop false 0 2 3, .emit false 4, .emit true 4]

def copy : ℕ → Program
  | 0 => skip
  | w + 1 => bit ++ (copy w).map (shift 4)

def start : Program := [.pop false 0 0 1, .pop false 0 2 0]

def code (w : ℕ) : Program := start ++ (copy w).map (shift 2)

theorem length (w : ℕ) : (code w).length = 4 * w + 7 := by
  have h : (copy w).length = 4 * w + 5 := by
    induction w with
    | zero => rfl
    | succ w ih => simp only [copy, List.length_append, List.length_map, ih]; change 4 + _ = _; omega
  simp only [code, List.length_append, List.length_map, h]
  change 2 + _ = _
  omega

private theorem consume {i j : ℕ} (hij : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 4))
    (bs rest acc : Bits) {f t : ℕ} {out tail : Bits}
    (h : trace skip f ⟨j, rest, [], acc⟩ = some (out, tail, t)) :
    trace skip (f + (frame bs).length) ⟨i, frame bs ++ rest, [], acc⟩ =
      some (out, tail, t + (frame bs).length) := by
  induction bs with
  | nil =>
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact congrArg (add 1) h
  | cons b bs ih =>
    rw [frame, List.length_cons, List.length_cons, ← Nat.add_assoc, ← Nat.add_assoc]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;>
      exact congrArg (add 1) (congrArg (add 1) ih)

private theorem clocks (ys suffix acc : Bits) {f t : ℕ} {out tail rem : Bits}
    (h : trace skip f ⟨0, frame suffix ++ tail, [], ys.reverse ++ acc⟩ =
      some (out, rem, t)) :
    trace (copy ys.length) (f + 3 * ys.length)
      ⟨0, frame (ys ++ suffix) ++ tail, [], acc⟩ = some (out, rem, t + 3 * ys.length) := by
  induction ys generalizing acc with
  | nil => simpa [copy] using h
  | cons b ys ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have he := QueueBoot.relocated bit (copy ys.length)
      ⟨0, frame (ys ++ suffix) ++ tail, [], b :: acc⟩ (f + 3 * ys.length)
    change trace (copy (ys.length + 1)) (f + 3 * ys.length)
      ⟨4, frame (ys ++ suffix) ++ tail, [], b :: acc⟩ = _ at he
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
    cases b <;> exact congrArg (add 1) (congrArg (add 1) (congrArg (add 1) (he.trans (ih _ h))))

def charge (ys : Bits) (m n : ℕ) := 3 * ys.length + 2 * m.size + 2 * n.size + 7

theorem execution (ys : Bits) (m n : ℕ) (tail : Bits) (f : ℕ) :
    trace (code ys.length) (f + charge ys m n)
      ⟨0, QueuePair.header ys m n ++ tail, [], []⟩ = some (ys, tail, charge ys m n) := by
  have e : trace skip (f + 1) ⟨4, tail, [], ys.reverse ++ []⟩ = some (ys, tail, 1) := by
    change some ((ys.reverse ++ []).reverse, tail, (1 : ℕ)) = _
    simp
  have hn := consume (.inr ⟨rfl, rfl⟩) n.bits _ _ e
  have hm := consume (.inl ⟨rfl, rfl⟩) (true :: m.bits) _ _ hn
  have hw := clocks ys (true :: m.bits) [] hm
  have he := QueueBoot.relocated start (copy ys.length)
    ⟨0, frame (ys ++ true :: m.bits) ++ (frame n.bits ++ tail), [], []⟩
    (f + 1 + (frame n.bits).length + (frame (true :: m.bits)).length + 3 * ys.length)
  have hh := congrArg (add 1) (congrArg (add 1) (he.trans hw))
  rw [QueuePair.header, FramePair.natural_frame, List.append_assoc, QueueHeader.output,
    List.append_assoc, List.singleton_append]
  have hlen : charge ys m n =
      1 + (frame n.bits).length + (frame (true :: m.bits)).length + 3 * ys.length + 2 := by
    simp only [charge, SystemFrames.frame_length, List.length_cons, Nat.size_eq_bits_len]
    omega
  rw [hlen, ← Nat.add_assoc f, ← Nat.add_assoc f, ← Nat.add_assoc f, ← Nat.add_assoc f]
  exact hh

def read (w : ℕ) (xs : Bits) := trace (code w) (2 * xs.length + 1) ⟨0, xs, [], []⟩

theorem reads (ys : Bits) (m n : ℕ) (tail : Bits) :
    read ys.length (QueuePair.header ys m n ++ tail) = some (ys, tail, charge ys m n) := by
  have h : charge ys m n ≤ 2 * (QueuePair.header ys m n ++ tail).length + 1 := by
    simp only [charge, QueuePair.header, QueueHeader.output, List.length_append, List.length_cons,
      List.length_nil, SystemFrames.frame_length, natural_length, Nat.size_eq_bits_len]
    omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le h
  rw [read, hf, Nat.add_comm]
  exact execution _ _ _ _ _

theorem threshold (ys : Bits) (m n : ℕ) (tail : Bits) (f : ℕ) :
    run (code ys.length) (QueuePair.header ys m n ++ tail) f =
      if charge ys m n ≤ f then some (ys, charge ys m n) else none :=
  QueueHeader.threshold (QueueHeader.exact_trace (reads ys m n tail)) f

end FlatnessBits.RowHeader
