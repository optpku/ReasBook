/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReader

/-! Emit a prefix-coded magnitude from a fixed-width unsigned word. -/
namespace FlatnessBits.EmitNatural
open Binary

/-- Move the word right, skip high zeros, restore significant digits
to the left, then emit a marker and payload for each bit and a terminator. -/
def code : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0,
   .pop true 7 3 5, .pop true 7 6 5, .push false true 4, .push false false 4,
   .pop false 12 8 9, .emit true 10, .emit true 11,
   .emit false 7, .emit true 7, .emit false 13, .halt]

def emit (xs : Bits) := run code xs (7 * xs.length + 5)
def cost (w a : ℕ) := 3 * w + 4 * a.size + 5

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private def frame (xs : Bits) : Bits := xs.flatMap (fun b ↦ [true, b]) ++ [false]

private theorem output (xs acc : Bits) :
    execute code (3 * xs.length + 3) ⟨7, xs, [], acc⟩ =
      some (acc.reverse ++ frame xs, 3 * xs.length + 3) := by
  induction xs generalizing acc with
  | nil =>
    change some ((false :: acc).reverse, 3) = _
    rw [List.reverse_cons]
    rfl
  | cons b xs ih =>
    let f := 3 * xs.length + 3
    have e : execute code (f + 3) ⟨7, b :: xs, [], acc⟩ =
        tick (tick (tick (execute code f ⟨7, xs, [], b :: true :: acc⟩))) := by cases b <;> rfl
    rw [List.length_cons, show 3 * (xs.length + 1) + 3 = f + 3 by unfold f; omega, e]
    unfold f
    rw [ih]
    simp [tick, frame]

private theorem restore (xs acc : Bits) :
    execute code (2 * xs.length + 1 + (3 * (xs.length + acc.length) + 3)) ⟨4, acc, xs, []⟩ =
      some (frame (xs.reverse ++ acc), 2 * xs.length + 1 + (3 * (xs.length + acc.length) + 3)) := by
  induction xs generalizing acc with
  | nil =>
    have e : execute code (3 * acc.length + 3 + 1) ⟨4, acc, [], []⟩ =
        tick (execute code (3 * acc.length + 3) ⟨7, acc, [], []⟩) := rfl
    rw [show 2 * ([] : Bits).length + 1 + (3 * (([] : Bits).length + acc.length) + 3) =
        3 * acc.length + 3 + 1 by simp; omega, e, output]
    rfl
  | cons b xs ih =>
    let f := 2 * xs.length + 1 + (3 * (xs.length + (b :: acc).length) + 3)
    have e : execute code (f + 2) ⟨4, acc, b :: xs, []⟩ =
        tick (tick (execute code f ⟨4, b :: acc, xs, []⟩)) := by cases b <;> rfl
    rw [show 2 * (b :: xs).length + 1 + (3 * ((b :: xs).length + acc.length) + 3) =
        f + 2 by unfold f; simp only [List.length_cons]; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

theorem leading (a : ℕ) : a.bits.reverse = [] ∨ ∃ bs, a.bits.reverse = true :: bs := by
  induction a using Nat.binaryRec' with
  | zero => exact .inl rfl
  | bit b a h ih =>
    rw [Nat.bits_append_bit a b h, List.reverse_cons]
    right
    rcases ih with e | ⟨bs, e⟩
    · have ha : a = 0 := by
        have he := congrArg List.length e
        rw [List.length_reverse, Nat.size_eq_bits_len, List.length_nil] at he
        exact Nat.size_eq_zero.mp he
      rw [e, h ha]
      exact ⟨[], rfl⟩
    · exact ⟨bs ++ [b], by rw [e]; rfl⟩

private theorem skip (a p : ℕ) :
    execute code (5 * a.size + 4 + p) ⟨3, [], List.replicate p false ++ a.bits.reverse, []⟩ =
      some (natural a, 5 * a.size + 4 + p) := by
  induction p with
  | zero =>
    have h := restore a.bits.reverse []
    rw [List.length_reverse, Nat.size_eq_bits_len, List.length_nil, List.reverse_reverse,
      List.append_nil, show 2 * a.size + 1 + (3 * (a.size + 0) + 3) = 5 * a.size + 4 by omega] at h
    have he : execute code (5 * a.size + 4) ⟨3, [], a.bits.reverse, []⟩ =
        execute code (5 * a.size + 4) ⟨4, [], a.bits.reverse, []⟩ := by
      rcases leading a with e | ⟨bs, e⟩ <;> rw [e] <;> rfl
    exact he.trans h
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append]
    change tick (execute code (5 * a.size + 4 + p)
      ⟨3, [], List.replicate p false ++ a.bits.reverse, []⟩) = _
    rw [ih]
    rfl

private theorem transfer (xs acc out : Bits) (f : ℕ)
    (h : execute code f ⟨3, [], xs.reverse ++ acc, []⟩ = some (out, f)) :
    execute code (f + 2 * xs.length + 1) ⟨0, xs, acc, []⟩ =
      some (out, f + 2 * xs.length + 1) := by
  induction xs generalizing acc with
  | nil =>
    change tick (execute code f ⟨3, [], acc, []⟩) = _
    rw [show execute code f ⟨3, [], acc, []⟩ = some (out, f) from h]
    rfl
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    let t := f + 2 * xs.length + 1
    have e : execute code (t + 2) ⟨0, b :: xs, acc, []⟩ =
        tick (tick (execute code t ⟨0, xs, b :: acc, []⟩)) := by cases b <;> rfl
    rw [List.length_cons, show f + 2 * (xs.length + 1) + 1 = t + 2 by unfold t; omega, e]
    unfold t
    rw [ih _ h]
    rfl

theorem padded (a p : ℕ) :
    word (a.size + p) a = a.bits ++ List.replicate p false := by
  induction a using Nat.binaryRec' with
  | zero =>
    simp only [Nat.size_zero, Nat.zero_add, show Nat.bits 0 = [] by rfl, List.nil_append, Nat.cast_zero]
    induction p <;> simp [word, low, List.replicate_succ, *]
  | bit b a h ih =>
    have hs : (Nat.bit b a).size = a.size + 1 := by
      rw [← Nat.size_eq_bits_len, Nat.bits_append_bit a b h, List.length_cons, Nat.size_eq_bits_len]
    have hb : low (Nat.bit b a) = b ∧ (Nat.bit b a : ℤ) / 2 = a := by
      cases b <;> simp [low, Nat.bit]; omega
    rw [hs, show a.size + 1 + p = a.size + p + 1 by omega, word, hb.1, hb.2, ih,
      Nat.bits_append_bit a b h, List.cons_append]

theorem execution (w a : ℕ) (h : a.size ≤ w) :
    emit (word w a) = some (natural a, cost w a) := by
  let p := w - a.size
  have hw : a.size + p = w := Nat.add_sub_of_le h
  have hs := transfer (word w a) [] (natural a) (5 * a.size + 4 + p) (by
    rw [← hw, padded, List.reverse_append, List.reverse_replicate, List.append_nil]
    exact skip a p)
  rw [word_length, show 5 * a.size + 4 + p + 2 * w + 1 = cost w a by unfold cost; omega] at hs
  rw [emit, word_length, show 7 * w + 5 = cost w a + 4 * p by unfold cost; omega]
  exact stable hs _

theorem bound (w a : ℕ) (h : a.size ≤ w) : cost w a ≤ 12 * w + 12 := by
  unfold cost
  omega

end FlatnessBits.EmitNatural
