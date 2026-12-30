/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamVisit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireCursor
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireJoin

/-! Feed the synchronized row reader into the live queue entry. -/
namespace FlatnessBits.StreamEntry
open LiftPath StreamVisit
open QueueDispatch (Event)
open WireJoin (source)
variable {k : ℕ} {ticks ys : Bits} {d : ℕ}

def step (k : ℕ) (ticks xs : Bits) : Option (Event k × ℕ) := do
  let (z, t) ← source k ticks xs
  let (v, q) ← WireCursor.read k z
  match v with
  | none => return (.stop, t + q)
  | some (a, tail) =>
    let (y, j) ← visit ticks z tail a
    return (y, t + (q + j))

theorem terminal (k : ℕ) (ticks : Bits) :
    ∃ g, CursorEntry.step k ticks [] = some (.stop, g) ∧
      step k ticks [] = some (.stop, g) := by
  obtain ⟨t, h, _⟩ := SelectiveEntry.emitted (QueueWire.stop k ticks)
  refine ⟨t + 4, ?_, ?_⟩ <;>
    simp [CursorEntry.step, step, WireJoin.source_eq, CursorEntry.source_eq, h,
      QueueCursor.terminal, WireCursor.terminal]

private theorem wrap {α : Type} {m n : ℕ} {x y : Option (α × ℕ)} (t q : ℕ)
    (h : Aligned m n x y) :
    Aligned m n (x.bind fun v ↦ some (v.1, t + (q + v.2)))
      (y.bind fun v ↦ some (v.1, t + (q + v.2))) := by
  cases h with
  | failed => exact .failed
  | same a j => exact .same a (t + (q + j))
  | rows a p j he hb => exact .rows a (t + (q + p)) (t + (q + j)) (by omega) (by omega)

theorem outcome {α : Type} {m n g : ℕ} {e : α} {y : Option (α × ℕ)}
    (h : Aligned m n (some (e, g)) y) :
    ∃ t, y = some (e, t) ∧ (t = g ∨ t + m.size + n.size = g + 4 * m + 3) ∧
      2 * t ≤ 3 * g := by
  cases h with
  | same => exact ⟨g, rfl, Or.inl rfl, by omega⟩
  | rows _ _ t he hb => exact ⟨t, rfl, Or.inr he, hb⟩

theorem paired (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (tail : Bits) :
    let xs := ResidualStorage.record r ++ tail
    Aligned r.s.m r.s.n (CursorEntry.step k ticks xs) (step k ticks xs) := by
  intro xs
  obtain ⟨t, ht, _⟩ := SelectiveEntry.emitted (QueueWire.record hd r tail)
  obtain ⟨q, _, _, hc⟩ := QueueCursor.live r ys tail
  simp only [xs, CursorEntry.step, step, WireJoin.source_eq, CursorEntry.source_eq, ht, WireCursor.live, hc,
    Option.bind_eq_bind, Option.bind_some]
  have h := agreement (BorrowCost.single hd).1 r tail
  exact wrap t (q + QueueCursor.charge r.s.n) h

theorem success {r : Residual k} {rs : BranchTape.Queue k} {e : Event k} {g : ℕ}
    (hp : 0 < CounterBits.value ticks)
    (ho : CursorEntry.step k ticks (ResidualStorage.encode (r :: rs)) = some (e, g)) :
    ∃ t, step k ticks (ResidualStorage.encode (r :: rs)) = some (e, t) ∧
      (t = g ∨ t + r.s.m.size + r.s.n.size = g + 4 * r.s.m + 3) ∧ 2 * t ≤ 3 * g := by
  obtain ⟨_, hc⟩ := QueueDebit.certified
  obtain ⟨_, _, hd, _⟩ := hc ticks hp
  have h := paired hd r (ResidualStorage.encode rs)
  change Aligned _ _ (CursorEntry.step k ticks (ResidualStorage.encode (r :: rs)))
    (step k ticks (ResidualStorage.encode (r :: rs))) at h
  rw [ho] at h
  exact outcome h

end FlatnessBits.StreamEntry
