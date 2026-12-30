/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CounterProgram
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutineRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLimit

/-! A fixed-dimensional queue uses a binary expansion counter. The
initial word is a constant of the program. Its writing and the actual
counter operations are charged, including high zeroes after a borrow. -/
namespace FlatnessBits.QueueDebit
open Polynomial

def initial (k : ℕ) : Bits × ℕ := RoutineRun.attach (QueueLimit.limit k).bits []

theorem written (k : ℕ) : initial k =
    ((QueueLimit.limit k).bits, (QueueLimit.limit k).bits.length + 2) := by
  simp [initial, RoutineRun.attached]

def debit (xs : Bits) : Option (Bits × ℕ) :=
  let z := RoutineRun.run CounterProgram.routine xs ⟨_, CounterProgram.emits xs⟩
  if z.1.isEmpty then none else some z

theorem result (xs : Bits) :
    debit xs = (CounterBits.pred xs).map (fun ys ↦ (ys, CounterProgram.cost xs)) := by
  unfold debit
  have he : RoutineRun.run CounterProgram.routine xs ⟨_, CounterProgram.emits xs⟩ =
      ((CounterBits.pred xs).getD [], CounterProgram.cost xs) :=
    RoutineRun.exact_run _ (CounterProgram.measured xs)
  rw [he]
  cases h : CounterBits.pred xs with
  | none => rfl
  | some ys =>
    have ne : ys ≠ [] := by
      obtain ⟨hv, hl⟩ := CounterBits.spec h
      intro e
      rw [e, List.length_nil] at hl
      rw [List.eq_nil_of_length_eq_zero hl.symm, CounterBits.value] at hv
      omega
    simp [ne]

theorem decreases {xs ys : Bits} {t : ℕ} (h : debit xs = some (ys, t)) :
    CounterBits.value ys < CounterBits.value xs := by
  rw [result, Option.map_eq_some_iff] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact (CounterBits.spec hz).1 ▸ Nat.lt_succ_self _

theorem certified : ∃ q : Polynomial ℕ, ∀ xs : Bits, 0 < CounterBits.value xs →
    ∃ ys t, debit xs = some (ys, t) ∧ CounterBits.value xs = CounterBits.value ys + 1 ∧
      ys.length = xs.length ∧ t ≤ q.eval xs.length := by
  refine ⟨4 * X + 2, ?_⟩
  intro xs hx
  cases h : CounterBits.pred xs with
  | none => exact (Nat.ne_of_gt hx (CounterBits.zero.mp h)).elim
  | some ys =>
    refine ⟨ys, CounterProgram.cost xs, by rw [result, h]; rfl,
      (CounterBits.spec h).1, (CounterBits.spec h).2, ?_⟩
    simpa [CounterProgram.cost] using CounterProgram.bound xs 0

end FlatnessBits.QueueDebit
