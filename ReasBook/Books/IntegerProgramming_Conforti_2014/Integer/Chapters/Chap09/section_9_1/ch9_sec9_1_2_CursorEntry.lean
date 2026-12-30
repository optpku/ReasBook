/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorVisit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IndexedCode

/-! Charge the bounded dimension program on every live visit.  Express any
avoided second read as an exact difference of two successful executions. -/
namespace FlatnessBits.CursorEntry
open LiftPath QueueDispatch QueueLayout QueueLocate
variable {k : ℕ} {ticks ys tail : Bits} {d : ℕ}

/-- Tail-recursive execution of the same wire, with no change of fuel,
outputs or counted steps. The array is an implementation of code lookup. -/
def source (k : ℕ) (ticks xs : Bits) : Option (Bits × ℕ) := do
  let (input, c) := QueueWire.prepare ticks xs
  let (z, t) ← IndexedCode.compute (QueueWire.machine k ticks.length) input
  return (z, c + t)

theorem source_eq (k : ℕ) (ticks xs : Bits) :
    source k ticks xs = SelectiveEntry.source k ticks xs := by
  simp only [source, IndexedCode.compute, IndexedCode.exact_run, SelectiveEntry.source]

def step (k : ℕ) (ticks xs : Bits) : Option (Event k × ℕ) := do
  let (z, t) ← source k ticks xs
  let (v, q) ← QueueCursor.read k z
  match v with
  | none => return (.stop, t + q)
  | some (a, tail) =>
    let (y, j) ← CursorVisit.visit ticks z tail a
    return (y, t + (q + j))

theorem terminal (k : ℕ) (ticks : Bits) :
    ∃ g, SelectiveEntry.step k ticks [] = some (.stop, g) ∧
      step k ticks [] = some (.stop, g) := by
  obtain ⟨t, h, _⟩ := SelectiveEntry.emitted (QueueWire.stop k ticks)
  exact ⟨t + 4, by simp [SelectiveEntry.step, h, inspect, QueueLocate.empty],
    by simp [step, source_eq, h, QueueCursor.terminal]⟩

/-- On directions the saved work is exactly the second parsing of the path
and ellipsoid. It includes their measured charges even when the path is empty. -/
theorem account (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (tail : Bits) :
    let xs := ResidualStorage.record r ++ tail
    match ResidualAnswer.visit r with
    | none => SelectiveEntry.step k ticks xs = none ∧ step k ticks xs = none
    | some (y, _) => ∃ g j s,
        SelectiveEntry.step k ticks xs = some (event ys tail y, g) ∧
        step k ticks xs = some (event ys tail y, j) ∧
        j + s = g + QueueCursor.charge r.s.n ∧
        (s = 0 ∨ ∃ l, ResidualPath.parse r.s.n k (suffixOf r tail) =
          some (r.path, ResidualFrame.pack r.ellipsoid ++ tail, l) ∧
          s = l + (3 * r.ellipsoid.elim 0 List.length + 4)) := by
  intro xs
  obtain ⟨t, ht, _⟩ := SelectiveEntry.emitted (QueueWire.record hd r tail)
  obtain ⟨q, hq, _, hc⟩ := QueueCursor.live r ys tail
  obtain ⟨p, l, hl⟩ := QueuePrefix.measured (BorrowCost.single hd).1 r
  obtain ⟨hp, hpath, hu⟩ := hl tail
  cases hv : ResidualAnswer.visit r with
  | none =>
    simp [xs, SelectiveEntry.step, step, source_eq, ht, inspect, hq, hc, failure hu hv,
      CursorVisit.failure hp hv]
  | some val =>
    obtain ⟨y, v⟩ := val
    obtain ⟨a, ho, hn⟩ := CursorVisit.paired hp hu hv
    let w := l + (3 * r.ellipsoid.elim 0 List.length + 4)
    refine ⟨t + (q + (v + extra (p + l + (3 * r.ellipsoid.elim 0 List.length + 4)) a)),
      t + (q + QueueCursor.charge r.s.n + (v + extra p a)), extra w a, ?_, ?_, ?_, ?_⟩
    · simp only [xs, SelectiveEntry.step, ht, inspect, hq, ho, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · simp only [xs, step, source_eq, ht, hc, hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · cases a <;> simp only [extra, w] <;> omega
    · cases a with
      | inl => exact Or.inl rfl
      | inr => exact Or.inr ⟨l, hpath, rfl⟩

end FlatnessBits.CursorEntry
