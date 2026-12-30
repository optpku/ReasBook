/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveQueue

/-! Exercise 9.10. Establish the queue invariant directly from the input.
The initializer writes the clock exactly once on pending systems. -/
namespace FlatnessBits.LiveSearch
open TapeEnd Polynomial
variable {k : ℕ} {xs : Bits}

def Good : DescentResult.Result k → Prop
  | .infeasible | .found _ => True
  | .pending r => r.ready ∧ 0 < r.s.n

theorem initial {e : DescentResult.Result k} {d : ℕ}
    (h : DescentInput.run xs = some (⟨k, e⟩, d)) : Good e := by
  cases hs : SystemReader.decode xs with
  | none => rw [(DescentInput.malformed xs).mpr hs] at h; cases h
  | some s =>
    obtain ⟨m, n, A, b⟩ := s
    rw [(SystemReader.decode_iff _ _).mp hs, SystemReader.Input.encode] at h
    obtain ⟨_, hc⟩ := DescentInput.textbook n
    obtain ⟨r, t, hr, hv, _⟩ := hc A b
    have he := (Prod.mk.inj (Option.some.inj (hr.symm.trans h))).1
    cases he
    cases e with
    | infeasible | found => trivial
    | pending r => exact ⟨hv.2.2.1.1, hv.1⟩

def resume : (e : DescentResult.Result k) → Good e → Option (Answer k × ℕ)
  | .infeasible, _ => some (none, 0)
  | .found x, _ => some (some x, 0)
  | .pending r, h => do
    let clk := QueueDebit.initial k
    let out := WireWriter.store [r] []
    let (a, t) ← LiveQueue.process k clk.1 out.1 (by
      simp only [out, WireWriter.store_eq]
      exact LiveQueue.start r h.1 h.2)
    return (a, out.2 + t + clk.2)

def charge : DescentResult.Result k → ℕ
  | .infeasible | .found _ => 0
  | .pending _ => (QueueLimit.limit k).bits.length + 2

theorem debit (e : DescentResult.Result k) (h : Good e) :
    resume e h = (StreamSearch.resume k e).map (fun r ↦ (r.1, r.2 + charge e)) := by
  cases e with
  | infeasible | found => rfl
  | pending r =>
    rw [resume, StreamSearch.resume, charge]
    simp only [LiveQueue.agrees, WireWriter.store_eq, QueueDebit.written]
    cases ho : QueueOutput.store [r] [] with
    | mk xs c =>
      simp only
      cases StreamQueue.process k (QueueLimit.limit k).bits xs <;> rfl

def run (xs : Bits) : Option (Bits × ℕ) :=
  match hd : DescentInput.run xs with
  | none => none
  | some (⟨_, e⟩, t) => do
    let (a, u) ← resume e (initial hd)
    let (ys, w) := WireWriter.witness a
    return (ys, t + u + w)

theorem accounting (xs : Bits) : run xs = (do
    let (⟨k, e⟩, t) ← DescentInput.run xs
    let (a, u) ← StreamSearch.resume k e
    let (ys, w) := QueueWitness.emit a
    return (ys, t + u + w + charge e)) := by
  rw [run]
  split
  · rename_i he
    rw [he]
    rfl
  · rename_i n e d he
    conv_rhs => rw [he]
    simp only [Option.bind_eq_bind, Option.bind_some, debit, WireWriter.witness_eq]
    cases StreamSearch.resume n e with
    | none => rfl
    | some v =>
      obtain ⟨a, t⟩ := v
      simp only [Option.map_some, Option.bind_some, Option.pure_def]
      congr 2
      omega

theorem transfer {e : DescentResult.Result k} {d : ℕ}
    (hd : DescentInput.run xs = some (⟨k, e⟩, d)) :
    run xs = (StreamSearch.run xs).map (fun r ↦ (r.1, r.2 + charge e)) := by
  rw [accounting, StreamSearch.run, hd]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases StreamSearch.resume k e <;> rfl

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run (system A b) = some (TapeReplay.encode a, t) ∧ valid A b a ∧
      (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := StreamSearch.certified k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨p + C ((QueueLimit.limit k).bits.length + 2), ?_⟩
  intro m A b
  obtain ⟨e, d, he, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, hl, hb⟩ := hp A b
  refine ⟨a, u + charge e, ?_, ha, by omega, ?_⟩
  · rw [transfer he, hu]; rfl
  · rw [eval_add, eval_C]
    have h : charge e ≤ (QueueLimit.limit k).bits.length + 2 := by
      cases e <;> simp [charge]
    omega

theorem same (xs : Bits) : (run xs).map Prod.fst = (StreamSearch.run xs).map Prod.fst := by
  cases h : DescentInput.run xs with
  | none => rw [accounting, StreamSearch.run, h]; rfl
  | some v =>
    obtain ⟨⟨n, e⟩, t⟩ := v
    rw [transfer h]
    cases StreamSearch.run xs <;> rfl

theorem malformed (xs : Bits) :
    run xs = none ↔ SystemReader.decode xs = none := by
  rw [← StreamSearch.malformed]
  have h := same xs
  cases ha : run xs <;> cases hb : StreamSearch.run xs <;> simp_all

theorem output (xs ys : Bits) :
    (∃ t, run xs = some (ys, t)) ↔
    (∃ u, StreamSearch.run xs = some (ys, u)) := by
  have convert (v : Option (Bits × ℕ)) :
      (∃ t, v = some (ys, t)) ↔ v.map Prod.fst = some ys := by
    rcases v with _ | ⟨z, t⟩ <;> simp
  rw [convert, convert, same]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, run (system A b) = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (output _ _).trans (StreamSearch.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run (system A b) = some (false :: vector z, t) := by
  simp only [output]
  exact StreamSearch.witness A b hf

end FlatnessBits.LiveSearch
