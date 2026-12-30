/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDispatch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueSavings

/-! Read the head and handle its certificate before deciding whether to
reconstruct the rational system. The wire is produced only once. -/
namespace FlatnessBits.SelectiveEntry
open QueueDispatch LiftPath QueueClockInput
variable {k : ℕ} {ticks ys xs z tail : Bits} {d : ℕ} {r : Residual k}

def source (k : ℕ) (ticks xs : Bits) : Option (Bits × ℕ) := do
  let a := QueueWire.machine k ticks.length
  let (input, c) := QueueWire.prepare ticks xs
  let (z, t) ← run a.code input (a.fuel input.length)
  return (z, c + t)

def step (k : ℕ) (ticks xs : Bits) : Option (Event k × ℕ) := do
  let (z, t) ← source k ticks xs
  let (y, v) ← QueueDispatch.inspect k ticks z
  return (y, t + v)

theorem emitted (h : (QueueWire.machine k ticks.length).Emits (wire ticks xs) z) :
    ∃ t, source k ticks xs = some (z, t) ∧ z.length < t := by
  obtain ⟨t, ht, hl, _⟩ := BitRoutine.measured h
  refine ⟨6 * ticks.length + 2 * xs.length + 6 + t, ?_, by omega⟩
  simp only [source, QueueWire.prepared, ht, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

theorem reference (k : ℕ) (ticks xs : Bits) :
    QueueWire.resume k ticks xs = (do
      let (z, t) ← source k ticks xs
      let (h, u) ← QueueUnpack.read k ticks z
      return (h, t + u)) := by
  simp only [source, QueueWire.resume, bind_assoc, pure_bind, Nat.add_assoc]

theorem terminal (k : ℕ) (ticks : Bits) :
    ∃ t, QueueWire.resume k ticks [] = some (none, t + 5) ∧
      step k ticks [] = some (.stop, t + 4) := by
  obtain ⟨t, ht, _⟩ := emitted (QueueWire.stop k ticks)
  refine ⟨t, ?_, ?_⟩
  · rw [reference, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueUnpack.empty, Option.pure_def]
  · rw [step, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, QueueDispatch.inspect,
      QueueLocate.empty, Option.pure_def]

/-- A shared prefix, the full reconstruction charge and the selective
scan charge. The scan costs strictly less than full reconstruction. -/
theorem fields (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (tail : Bits) :
    let xs := ResidualStorage.record r ++ tail
    ∃ z t u q, source k ticks xs = some (z, t) ∧
      QueueUnpack.read k ticks z = some (some (ys, r, tail), u) ∧
      QueueLocate.probe k z = some (some (QueueLocate.view r), q) ∧ q < u := by
  intro xs
  obtain ⟨t, ht, _⟩ := emitted (QueueWire.record hd r tail)
  obtain ⟨q, v, w, _, _, hq, hu⟩ := QueueSavings.difference (BorrowCost.single hd).1 r tail
  exact ⟨_, t, _, q, ht, hu, hq, by omega⟩

theorem account (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (tail : Bits) :
    let xs := ResidualStorage.record r ++ tail
    ∃ t u q, QueueWire.resume k ticks xs = some (some (ys, r, tail), t + u) ∧
      q < u ∧
      match ResidualAnswer.visit r with
      | none => step k ticks xs = none
      | some (y, v) => ∃ f, (f = 0 ∨ f = u) ∧
          step k ticks xs = some (event ys tail y, t + (q + (v + f))) := by
  intro xs
  obtain ⟨z, t, u, q, hs, hr, hq, hb⟩ := fields hd r tail
  refine ⟨t, u, q, ?_, hb, ?_⟩
  · unfold xs
    rw [reference, hs]
    simp only [Option.bind_eq_bind, Option.bind_some, hr, Option.pure_def]
  · cases hv : ResidualAnswer.visit r with
    | none =>
      simp [xs, step, hs, QueueDispatch.inspect, hq, QueueDispatch.failure hr hv]
    | some val =>
      obtain ⟨y, v⟩ := val
      obtain ⟨f, hf, he⟩ := QueueDispatch.replay hr hv
      refine ⟨f, hf, ?_⟩
      simp only [xs, step, hs, QueueDispatch.inspect, hq, Option.bind_eq_bind,
        Option.bind_some, he, Option.pure_def]

end FlatnessBits.SelectiveEntry
