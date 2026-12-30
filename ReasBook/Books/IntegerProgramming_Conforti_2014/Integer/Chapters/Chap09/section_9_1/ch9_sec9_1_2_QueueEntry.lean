/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueFront
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueTransfer

/-! Resume parsing just after the consumed row count. The first three
operations are a single machine trace. The remaining parsers charge
their own word operations without rereading the row count. -/
namespace FlatnessBits.QueueEntry
open LiftPath BranchTape ReadSystem ResidualStorage

def rest (k m : ℕ) : Parser (Residual k) := fun xs ↦ do
  let (n, y, u) ← ReadDigits.nat xs
  let (rows, z, v) ← many (many ReducedInput.fraction n) m y
  let (b, last, w) ← many ReducedInput.fraction m z
  let (p, zs, a) ← ResidualPath.parse n k last
  let (e, tail, c) ← ResidualFrame.parse zs
  return (⟨⟨m, n, Matrix.of rows, b⟩, e, p⟩, tail, u + v + w + a + c)

theorem split (k : ℕ) (xs : Bits) :
    QueueInput.parse k xs = (do
      let (m, s, t) ← ReadDigits.nat xs
      let (r, tail, u) ← rest k m s
      return (r, tail, t + u)) := by
  simp only [QueueInput.parse, PolyReader.parse, rest, bind_assoc, pure_bind, Nat.add_assoc]

def consume (k : ℕ) (v : Option (Option (Bits × ℕ × Bits) × ℕ)) :
    Option (Option (Bits × Residual k × Bits) × ℕ) := do
  let (head, t) ← v
  match head with
  | none => return (none, t)
  | some (ys, m, s) =>
    let (r, tail, u) ← rest k m s
    return (some (ys, r, tail), t + u)

def read (k : ℕ) (ticks xs : Bits) := consume k (QueueFront.read ticks xs)

theorem empty (k : ℕ) (ticks : Bits) : read k ticks [] = some (none, 3) := by
  rw [read, consume, QueueFront.empty]
  rfl

theorem live (k : ℕ) (ticks xs : Bits) (h : xs ≠ []) :
    read k ticks xs = (do
      let (ys, d) ← QueueDebit.debit ticks
      let (r, tail, i) ← QueueInput.parse k xs
      return (some (ys, r, tail), 4 + d + i)) := by
  rw [read, consume, QueueFront.next _ _ h, split]
  simp only [bind_assoc, pure_bind, Nat.add_assoc]

theorem decreases {k : ℕ} {ticks xs ys tail : Bits} {r : Residual k} {t : ℕ}
    (h : read k ticks xs = some (some (ys, r, tail), t)) :
    CounterBits.value ys < CounterBits.value ticks := by
  by_cases he : xs = []
  · rw [he, empty] at h
    cases h
  rw [live _ _ _ he] at h
  obtain ⟨⟨zs, d⟩, hd, hx⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v, a, i⟩, _, hy⟩ := Option.bind_eq_some_iff.mp hx
  have hzs : zs = ys := (Prod.mk.inj (Option.some.inj
    (Prod.mk.inj (Option.some.inj hy)).1)).1
  subst zs
  exact QueueDebit.decreases hd

theorem first {k : ℕ} (r : Residual k) (ticks ys : Bits) {d : ℕ}
    (hd : QueueDebit.debit ticks = some (ys, d)) :
    ∃ t, t ≤ 4 + d + QueueInput.bound.eval (record r).length ∧
      ∀ tail, read k ticks (record r ++ tail) = some (some (ys, r, tail), t) := by
  obtain ⟨i, hi, hr⟩ := QueueTransfer.read r
  refine ⟨4 + d + i, Nat.add_le_add_left hi _, ?_⟩
  intro tail
  rw [live _ _ _ (nonempty r tail), hd, hr]
  rfl

end FlatnessBits.QueueEntry
