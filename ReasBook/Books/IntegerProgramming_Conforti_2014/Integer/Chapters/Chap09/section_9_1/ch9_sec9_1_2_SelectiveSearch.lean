/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SelectiveQueue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedDecision

/-! Selective decoding at live queue entries. The execution bound includes the
scan and the actual data transfers of each selected branch. It excludes host
control, program construction and fuel evaluation. -/
namespace FlatnessBits.SelectiveSearch
open Polynomial TapeEnd BranchTape LiftPath ResidualStorage

def resume (k : ℕ) {n : ℕ} :
    DescentResult.Result n → Option (TapeEnd.Answer n × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (xs, c) := QueueOutput.store [r] []
    let (a, t) ← SelectiveQueue.process n (QueueLimit.limit k).bits xs
    return (a, c + t)

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (⟨k, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume k e
  let (ys, w) := QueueWitness.emit a
  return (ys, t + u + w)

theorem bound {k j : ℕ} {e : DescentResult.Result k} {a : TapeEnd.Answer k} {u : ℕ}
    (h : FramedSearch.resume j e = some (a, u)) :
    ∃ t, resume j e = some (a, t) ∧ t ≤ 2 * u := by
  cases e with
  | infeasible | found => exact ⟨u, h, by omega⟩
  | pending r =>
    have hs := (FramedSearch.serialization r).1
    rw [FramedSearch.resume, hs] at h
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨t, ht, hb⟩ := SelectiveQueue.bound hv
    refine ⟨QueueOutput.debit [r] [] + t, ?_, by omega⟩
    rw [resume, hs]
    simp only [Option.bind_eq_bind, ht, Option.bind_some, Option.pure_def]

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {e v},
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    ∃ a t, resume k e = some (a, t) ∧ valid A b a ∧
      v + t + output a ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := FramedSearch.process k
  refine ⟨2 * p, ?_⟩
  intro m A b e v hv
  obtain ⟨a, u, hu, ha, hb⟩ := hp A b hv
  obtain ⟨t, ht, hc⟩ := bound hu
  refine ⟨a, t, ht, ha, ?_⟩
  rw [eval_mul, eval_ofNat]
  omega

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run (system A b) = some (TapeReplay.encode a, t) ∧ valid A b a ∧
      (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := process k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨p + (SignedVectorWriter.budget.comp (2 * p + 1) + (2 * p + 1)), ?_⟩
  intro m A b
  obtain ⟨e, t, ht, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, hb⟩ := hp A b ht
  obtain ⟨w, hw, hw', hw''⟩ := QueueWitness.written a
  refine ⟨a, t + u + w, ?_, ha, by omega, ?_⟩
  · rw [run, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, hu, hw, Option.pure_def]
  · have hl : (TapeReplay.encode a).length ≤
        (2 * p + 1).eval (rational_linear_system_encoding_size A b) := by
      rw [QueueWitness.length, eval_add, eval_mul, eval_ofNat, eval_one]
      omega
    rw [eval_add, eval_add, eval_comp, Nat.add_assoc (t + u)]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (Nat.add_le_add (hw''.trans (evalMono _ hl)) hl)

theorem same (xs : Bits) :
    (run xs).map Prod.fst = (FramedSearch.run xs).map Prod.fst := by
  cases hs : SystemReader.decode xs with
  | none =>
    rw [(FramedDecision.malformed xs).mpr hs, run,
      (DescentInput.malformed xs).mpr hs]
    rfl
  | some s =>
    have hx := (SystemReader.decode_iff _ _).mp hs
    subst xs
    obtain ⟨m, n, A, b⟩ := s
    obtain ⟨_, hd⟩ := DescentInput.textbook n
    obtain ⟨e, t, he, _⟩ := hd A b
    obtain ⟨_, hp⟩ := FramedSearch.process n
    obtain ⟨a, u, hu, _⟩ := hp A b he
    obtain ⟨v, hv, _⟩ := bound hu
    rw [SystemReader.Input.encode, run, FramedSearch.run, he]
    simp only [Option.bind_eq_bind, Option.bind_some, hv, hu, Option.pure_def, Option.map_some]

theorem malformed (xs : Bits) :
    run xs = none ↔ SystemReader.decode xs = none := by
  rw [← FramedDecision.malformed]
  have h := same xs
  cases ha : run xs <;> cases hb : FramedSearch.run xs <;> simp_all

theorem output (xs ys : Bits) :
    (∃ t, run xs = some (ys, t)) ↔
    (∃ u, FramedSearch.run xs = some (ys, u)) := by
  have convert (v : Option (Bits × ℕ)) :
      (∃ t, v = some (ys, t)) ↔ v.map Prod.fst = some ys := by
    rcases v with _ | ⟨z, t⟩ <;> simp
  rw [convert, convert, same]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run (system A b) = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (output _ _).trans (FramedDecision.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run (system A b) = some (false :: vector z, t) := by
  simp only [output]
  exact FramedDecision.witness A b hf

end FlatnessBits.SelectiveSearch
