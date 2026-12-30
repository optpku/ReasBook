/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLayout

/-! Fixed code for a variable queue clock. The word on the input stack is the
reversed fixed-width clock followed by the queue. Each clock bit is moved
onto the right stack in two instructions, even when the queue is empty. -/
namespace FlatnessBits.QueueClockInput
open Binary Polynomial ProgramChain ReadDigits QueueFront

def moveBit : Program := [.pop false 0 1 2, .push true false 3, .push true true 3]

def load : ℕ → Program
  | 0 => QueueFront.code
  | w + 1 => moveBit ++ (load w).map (shift 3)

theorem loading (bs xs ys : Bits) (f : ℕ) :
    trace (load bs.length) (f + 2 * bs.length) ⟨0, bs ++ xs, ys, []⟩ =
      add (2 * bs.length) (trace QueueFront.code f ⟨0, xs, bs.reverse ++ ys, []⟩) := by
  induction bs generalizing ys with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.reverse_nil,
      List.nil_append, load]
    generalize trace _ _ _ = v
    rcases v with _ | ⟨a, x, t⟩ <;> rfl
  | cons b bs ih =>
    have he := QueueBoot.relocated moveBit (load bs.length)
      ⟨0, bs ++ xs, b :: ys, []⟩ (f + 2 * bs.length)
    change trace (load (bs.length + 1)) (f + 2 * bs.length) ⟨3, bs ++ xs, b :: ys, []⟩ = _ at he
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    have step : trace (load (bs.length + 1)) (f + 2 * bs.length + 2)
        ⟨0, (b :: bs) ++ xs, ys, []⟩ =
        add 1 (add 1 (trace (load (bs.length + 1)) (f + 2 * bs.length)
          ⟨3, bs ++ xs, b :: ys, []⟩)) := by cases b <;> rfl
    rw [step, he, ih, plus, plus, List.reverse_cons, List.append_assoc, List.singleton_append]

def wire (ticks xs : Bits) := ticks.reverse ++ xs

theorem start (ticks xs : Bits) :
    trace (load ticks.length) (fuel ticks xs + 2 * ticks.length) ⟨0, wire ticks xs, [], []⟩ =
      add (2 * ticks.length) (raw ticks xs) := by
  simpa only [wire, raw, List.length_reverse, List.reverse_reverse, List.append_nil] using
    loading ticks.reverse xs [] (fuel ticks xs)

def header (w : ℕ) : BitRoutine :=
  ⟨QueueFlush.code (load w), fun l ↦ 5 * w + 2 * l + 11,
    ⟨C (5 * w) + 2 * X + 11, by intro l; simp⟩⟩

theorem empty (ticks : Bits) :
    let p := header ticks.length
    let xs := wire ticks []
    run p.code xs (p.fuel xs.length) = some (frame [true], 2 * ticks.length + 7) := by
  intro p xs
  have h := start ticks []
  rw [QueueFront.stop] at h
  change trace _ _ _ = some ([true], [], 3 + 2 * ticks.length) at h
  have he := QueueFlush.run_exact h
  simp only [List.length_cons, List.length_nil, List.append_nil] at he
  rw [show 3 + 2 * ticks.length + (0 + 1) + 2 * 0 + 3 = 2 * ticks.length + 7 by omega] at he
  refine run_mono he ?_
  simp only [p, header, xs, wire, List.length_append, List.length_reverse, List.length_nil]
  omega

theorem live_header {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (m : ℕ) (tail : Bits) :
    let p := header ticks.length
    let xs := wire ticks (natural m ++ tail)
    let out := QueueHeader.output ys m
    run p.code xs (p.fuel xs.length) = some (frame out ++ tail,
      QueueHeader.charge ticks d m + ticks.length + out.length + 2 * tail.length + 3) := by
  intro p xs out
  have hl := (QueueHeader.linear hd m).2
  have hw := (BorrowCost.single hd).1
  have hn : natural m ++ tail ≠ [] := by
    intro he
    have hh := congrArg List.length he
    rw [List.length_append, natural_length, List.length_nil] at hh
    omega
  have hr : row (natural m ++ tail) = some (m.bits, tail, 3 * m.size + 2) := by
    unfold row
    rw [FramePair.natural_frame]
    have h := ResidualFrame.payload m.bits tail [] (2 * (frame m.bits ++ tail).length)
      (by rw [List.length_append, SystemFrames.frame_length]; omega)
    simpa only [List.reverse_nil, List.nil_append, Nat.size_eq_bits_len] using h
  have ht : trace (load ticks.length) (fuel ticks (natural m ++ tail) + 2 * ticks.length)
      ⟨0, xs, [], []⟩ = some (out, tail, QueueHeader.charge ticks d m + ticks.length) := by
    unfold xs
    rw [start, live _ _ hn, hr]
    rw [QueueDebit.result, Option.map_eq_some_iff] at hd
    obtain ⟨z, hz, he⟩ := hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [hz, QueueFront.add, attach, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      List.cons_append, out, QueueHeader.output, QueueHeader.charge, Option.some.injEq,
      Prod.mk.injEq]
    exact ⟨trivial, trivial, by omega⟩
  refine run_mono (QueueFlush.run_exact ht) ?_
  simp only [p, header, xs, wire, List.length_reverse, List.length_append, natural_length,
    out, QueueHeader.output, List.length_cons, List.length_nil, Nat.size_eq_bits_len]
  omega

end FlatnessBits.QueueClockInput
