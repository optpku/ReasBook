/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueFlush
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueBoot
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BorrowCost

/-! The first queue operation admits a sharp fuel threshold independent
of the unseen suffix. Both the observable stack and the ordinary run
are certified. Only the header is emitted by this program. -/
namespace FlatnessBits.QueueHeader
open ReadDigits (trace)
open QueueBoot (code)
open BorrowCost (ones)

theorem exact_trace {p : Program} {f t : ℕ} {s : Config} {out tail : Bits}
    (h : trace p f s = some (out, tail, t)) :
    trace p t s = some (out, tail, t) := by
  induction f generalizing t s tail out with
  | zero => cases h
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [trace, hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp only [trace, hi, Option.bind_eq_bind, Option.bind_some, ha,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [trace, hi, ha]
      | some q =>
        rw [trace, hi] at h
        simp only [Option.bind_eq_bind, Option.bind_some, ha] at h
        obtain ⟨⟨a, b, u⟩, hu, he⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
        rw [trace, hi]
        simp only [Option.bind_eq_bind, Option.bind_some, ha, ih hu, Option.pure_def]

theorem threshold {p : Program} {t : ℕ} {s : Config} {out tail : Bits}
    (h : trace p t s = some (out, tail, t)) (f : ℕ) :
    execute p f s = if t ≤ f then some (out, t) else none := by
  have he : execute p t s = some (out, t) := by rw [← ReadDigits.projection, h]; rfl
  split
  · rename_i ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact stable he _
  · rename_i ht
    cases hf : execute p f s with
    | none => rfl
    | some v =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge ht)
      rw [hk, stable hf] at he
      have hv := Option.some.inj he
      subst v
      have hb := (cost_bounds hf).2.1
      omega

def output (ys : Bits) (m : ℕ) := false :: (ys ++ [true] ++ m.bits)

def charge (ticks : Bits) (d m : ℕ) := ticks.length + 4 + d + 3 * m.size + 2

theorem live {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (m : ℕ) (tail : Bits) :
    trace (code ticks) (charge ticks d m) ⟨0, natural m ++ tail, [], []⟩ =
      some (output ys m, tail, charge ticks d m) := by
  have hn : natural m ++ tail ≠ [] := by
    intro he
    have hl := congrArg List.length he
    rw [List.length_append, natural_length, List.length_nil] at hl
    omega
  have hr : QueueFront.row (natural m ++ tail) = some (m.bits, tail, 3 * m.size + 2) := by
    unfold QueueFront.row
    rw [FramePair.natural_frame]
    have h := ResidualFrame.payload m.bits tail [] (2 * (Binary.frame m.bits ++ tail).length)
      (by rw [List.length_append, SystemFrames.frame_length]; omega)
    simpa only [List.reverse_nil, List.nil_append, Nat.size_eq_bits_len] using h
  have hb := QueueBoot.start ticks (natural m ++ tail)
  rw [QueueFront.live _ _ hn] at hb
  rw [QueueDebit.result, Option.map_eq_some_iff] at hd
  obtain ⟨z, hz, he⟩ := hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [hz, hr] at hb
  apply exact_trace (f := QueueFront.fuel ticks (natural m ++ tail) + ticks.length)
  rw [hb]
  simp only [QueueFront.add, QueueFront.attach, Option.bind_some, Option.bind_eq_bind,
    Option.pure_def, List.cons_append, output, charge, Option.some.injEq, Prod.mk.injEq]
  exact ⟨trivial, trivial, by omega⟩

theorem ordinary {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (m : ℕ) (tail : Bits) (f : ℕ) :
    run (code ticks) (natural m ++ tail) f =
      if charge ticks d m ≤ f then some (output ys m, charge ticks d m) else none :=
  threshold (live hd m tail) f

theorem linear {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (m : ℕ) :
    charge ticks d m + 2 * ones ticks = 3 * ticks.length + 11 + 3 * m.size + 2 * ones ys ∧
      charge ticks d m ≤ 5 * ticks.length + 3 * m.size + 8 := by
  obtain ⟨_, he⟩ := BorrowCost.single hd
  have hb := CounterProgram.bound ticks 0
  rw [QueueDebit.result, Option.map_eq_some_iff] at hd
  obtain ⟨_, _, hd⟩ := hd
  have h := (Prod.mk.inj hd).2
  unfold CounterProgram.cost at h
  unfold charge
  omega

theorem record {k : ℕ} (r : LiftPath.Residual k) (j : ℕ) :
    let ticks := (QueueLimit.limit j).bits
    ∃ ys t, CounterBits.value ys + 1 = QueueLimit.limit j ∧ ys.length = ticks.length ∧
      t ≤ 5 * ticks.length + 3 * r.s.m.size + 8 ∧
      ∀ tail f, run (code ticks) (ResidualStorage.record r ++ tail) f =
        if t ≤ f then some (output ys r.s.m, t) else none := by
  intro ticks
  have hl : 0 < QueueLimit.limit j := by
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      rw [QueueLimit.limit]
      exact Nat.mul_pos (by omega) ih
  obtain ⟨_, hp⟩ := QueueDebit.certified
  obtain ⟨ys, d, hd, hv, hw, _⟩ := hp ticks (by rw [CounterBits.bits]; exact hl)
  rw [CounterBits.bits] at hv
  refine ⟨ys, charge ticks d r.s.m, hv.symm, hw, (linear hd _).2, ?_⟩
  intro tail f
  simp only [ResidualStorage.record, SystemReader.Input.encode, system, List.append_assoc]
  exact ordinary hd _ _ _


open Polynomial

def routine (ticks : Bits) : BitRoutine where
  code := QueueFlush.code (code ticks)
  fuel := fun l ↦ 6 * ticks.length + 2 * l + 11
  polynomial := ⟨C (6 * ticks.length) + 2 * X + 11, fun n ↦ by simp⟩

/-- The ordinary machine now supplies *both* the framed header and the
unconsumed suffix. Its cost includes two instructions per copied bit. -/
theorem transfer {ticks ys : Bits} {d : ℕ} (hd : QueueDebit.debit ticks = some (ys, d))
    (m : ℕ) (tail : Bits) :
    let p := routine ticks
    let xs := natural m ++ tail
    let out := output ys m
    run p.code xs (p.fuel xs.length) =
      some (Binary.frame out ++ tail, charge ticks d m + out.length + 2 * tail.length + 3) := by
  intro p xs out
  refine run_mono (QueueFlush.run_exact (live hd m tail)) ?_
  change charge ticks d m + (output ys m).length + 2 * tail.length + 3 ≤
    6 * ticks.length + 2 * (natural m ++ tail).length + 11
  have ht := (linear hd m).2
  have hl := (BorrowCost.single hd).1
  simp only [output, List.length_cons, List.length_append, List.length_nil, Nat.size_eq_bits_len,
    natural_length]
  omega

theorem empty (ticks : Bits) :
    let p := routine ticks
    run p.code [] (p.fuel 0) = some (Binary.frame [true], ticks.length + 7) := by
  intro p
  have he := QueueBoot.start ticks []
  rw [QueueFront.stop] at he
  change ReadDigits.trace _ _ _ = some ([true], [], 3 + ticks.length) at he
  have hc := QueueFlush.run_exact he
  simp only [List.length_nil, List.length_cons, List.append_nil] at hc
  rw [show 3 + ticks.length + (0 + 1) + 2 * 0 + 3 = ticks.length + 7 by omega] at hc
  apply run_mono hc
  change ticks.length + 7 ≤ 6 * ticks.length + 2 * 0 + 11
  omega

end FlatnessBits.QueueHeader
