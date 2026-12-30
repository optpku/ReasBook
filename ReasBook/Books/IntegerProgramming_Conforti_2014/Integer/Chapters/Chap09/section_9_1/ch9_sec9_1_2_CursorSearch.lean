/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorQueue

/-! Lift the measured queue change through initial descent and final output.
For fixed dimension the added control budget is constant across all input
lengths. No host dispatch or fuel evaluation is included in this subtotal. -/
namespace FlatnessBits.CursorSearch
open Polynomial TapeEnd BranchTape LiftPath ResidualStorage

def resume (k : ℕ) {n : ℕ} :
    DescentResult.Result n → Option (TapeEnd.Answer n × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (xs, c) := QueueOutput.store [r] []
    let (a, t) ← CursorQueue.process n (QueueLimit.limit k).bits xs
    return (a, c + t)

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (⟨k, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume k e
  let (ys, w) := QueueWitness.emit a
  return (ys, t + u + w)

theorem bound {k j : ℕ} {e : DescentResult.Result k} {a : TapeEnd.Answer k} {u : ℕ}
    (h : SelectiveSearch.resume j e = some (a, u)) :
    ∃ t, resume j e = some (a, t) ∧ t ≤ u + QueueLimit.limit j * QueueCursor.charge k := by
  cases e with
  | infeasible | found => exact ⟨u, h, by omega⟩
  | pending r =>
    have hs := (FramedSearch.serialization r).1
    rw [SelectiveSearch.resume, hs] at h
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨t, ht, hb⟩ := CursorQueue.bound hv
    rw [CounterBits.bits] at hb
    refine ⟨QueueOutput.debit [r] [] + t, ?_, by omega⟩
    rw [resume, hs]
    simp only [Option.bind_eq_bind, ht, Option.bind_some, Option.pure_def]

def overhead (k : ℕ) := QueueLimit.limit k * QueueCursor.charge k

theorem transfer {k : ℕ} {xs ys : Bits} {e : DescentResult.Result k} {d u : ℕ}
    (hd : DescentInput.run xs = some (⟨k, e⟩, d))
    (hu : SelectiveSearch.run xs = some (ys, u)) :
    ∃ t, run xs = some (ys, t) ∧ t ≤ u + overhead k := by
  rw [SelectiveSearch.run, hd] at hu
  simp only [Option.bind_eq_bind, Option.bind_some] at hu
  obtain ⟨⟨a, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨t, ht, hb⟩ := bound hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨d + t + (QueueWitness.emit a).2, ?_, ?_⟩
  · simp only [run, hd, Option.bind_eq_bind, Option.bind_some, ht, Option.pure_def]
  · unfold overhead
    dsimp only
    omega

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run (system A b) = some (TapeReplay.encode a, t) ∧ valid A b a ∧
      (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := SelectiveSearch.certified k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨p + C (overhead k), ?_⟩
  intro m A b
  obtain ⟨e, d, he, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, _, hb⟩ := hp A b
  obtain ⟨t, ht, hc⟩ := transfer he hu
  refine ⟨a, t, ht, ha, ?_, ?_⟩
  · rw [run, he] at ht
    simp only [Option.bind_eq_bind, Option.bind_some] at ht
    obtain ⟨⟨b, v⟩, _, h⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨w, hw, hw', _⟩ := QueueWitness.written b
    simp only [hw, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    omega
  · rw [eval_add, eval_C]
    omega

theorem same (xs : Bits) :
    (run xs).map Prod.fst = (SelectiveSearch.run xs).map Prod.fst := by
  cases hs : SystemReader.decode xs with
  | none =>
    rw [(SelectiveSearch.malformed xs).mpr hs, run, (DescentInput.malformed xs).mpr hs]
    rfl
  | some s =>
    have hx := (SystemReader.decode_iff _ _).mp hs
    subst xs
    obtain ⟨m, n, A, b⟩ := s
    obtain ⟨_, hd⟩ := DescentInput.textbook n
    obtain ⟨e, t, he, _⟩ := hd A b
    obtain ⟨_, hp⟩ := SelectiveSearch.certified n
    obtain ⟨a, u, hu, _⟩ := hp A b
    obtain ⟨v, hv, _⟩ := transfer he hu
    rw [SystemReader.Input.encode, hv, hu]
    rfl

theorem malformed (xs : Bits) :
    run xs = none ↔ SystemReader.decode xs = none := by
  rw [← SelectiveSearch.malformed]
  have h := same xs
  cases ha : run xs <;> cases hb : SelectiveSearch.run xs <;> simp_all

theorem output (xs ys : Bits) :
    (∃ t, run xs = some (ys, t)) ↔
    (∃ u, SelectiveSearch.run xs = some (ys, u)) := by
  have convert (v : Option (Bits × ℕ)) :
      (∃ t, v = some (ys, t)) ↔ v.map Prod.fst = some ys := by
    rcases v with _ | ⟨z, t⟩ <;> simp
  rw [convert, convert, same]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run (system A b) = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (output _ _).trans (SelectiveSearch.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run (system A b) = some (false :: vector z, t) := by
  simp only [output]
  exact SelectiveSearch.witness A b hf

end FlatnessBits.CursorSearch
