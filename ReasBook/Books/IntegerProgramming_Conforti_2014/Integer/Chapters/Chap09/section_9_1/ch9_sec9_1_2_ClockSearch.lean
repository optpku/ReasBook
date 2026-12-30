/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClockQueue

/-! Exercise 9.10, conditional search with explicit clocks. The dimension,
the coefficient list and the solver code are fixed parameters. The only
instance data are the original system bits. The count covers the actual
component machines, not all host decoding, storage or list operations. -/
namespace FlatnessBits.ClockSearch
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial TapeEnd

def resume (k : ℕ) (cs : List ℕ) (code : Program) {n : ℕ} :
    DescentResult.Result n → Option (TapeEnd.Answer n × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (ticks, d) := QueueDebit.initial k
    let (a, u) ← ClockQueue.loop cs code ticks [r]
    return (a, d + u)

def search (k : ℕ) (cs : List ℕ) (code : Program) (xs : Bits) :
    Option (Bits × ℕ) := do
  let (⟨_, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume k cs code e
  let (ys, w) := RoutineRun.answer a
  return (ys, t + u + w)

theorem process (k : ℕ) (s : Solver) (cs : List ℕ) (hf : ClockStep.Fits s cs) :
    ∃ f : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {e v},
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    ∃ a t, resume k cs s.code e = some (a, t) ∧ valid A b a ∧
      v + t + output a ≤ f.eval (rational_linear_system_encoding_size A b) := by
  let w := (QueueLimit.limit k).bits.length
  obtain ⟨p, hp⟩ := ClockQueue.certified k s cs hf w
  obtain ⟨q, hq⟩ := DescentReplay.cost k
  refine ⟨q + (C (w + 2) + (iter p (weight k)).comp (q + 1)), ?_⟩
  intro hs m A b e v ht
  have h := DescentInput.valid A b ht
  have hb := hq A b e v ht
  rw [eval_add, eval_add, eval_C, eval_comp, eval_add, eval_one]
  cases e with
  | infeasible => exact ⟨none, 0, rfl, h, hb.trans (Nat.le_add_right _ _)⟩
  | found z =>
    refine ⟨some z, 0, rfl, h, ?_⟩
    rw [Nat.add_zero]
    exact hb.trans (Nat.le_add_right _ _)
  | pending r =>
    have hl : live [r] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨h.2.2.1.1, h.1⟩
    have hi : total [r] ≤ CounterBits.value (QueueLimit.limit k).bits := by
      rw [CounterBits.bits]
      exact (initial r).trans (QueueLimit.enough k)
    obtain ⟨a, u, hu, ha, hu'⟩ := hp hs A b _ [r] le_rfl hl
      (PendingBranch.start A b h.2.2.1) hi
    refine ⟨a, w + 2 + u, ?_, ha, ?_⟩
    · rw [resume, QueueDebit.written]
      simp only [Option.bind_eq_bind, hu, Option.bind_some, Option.pure_def, w]
    · change v + r.costSize ≤ _ at hb
      rw [Nat.add_assoc, Nat.add_assoc (w + 2)]
      refine Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
        (Nat.add_le_add_left (hu'.trans (QueuePolynomial.mono p (initial r) ?_)) _)
      rw [cons]
      have : storage ([] : Queue k) = 0 := rfl
      omega

theorem from_input (k : ℕ) (s : Solver) (cs : List ℕ) (hf : ClockStep.Fits s cs) :
    ∃ f : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, search k cs s.code (system A b) = some (TapeReplay.encode a, t) ∧
      valid A b a ∧ t + (TapeReplay.encode a).length ≤
        f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := process k s cs hf
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨6 * p + 4, ?_⟩
  intro hs m A b
  obtain ⟨e, t, ht, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, hb⟩ := hp hs A b ht
  refine ⟨a, t + u + (4 * output a + 3), ?_, ha, ?_⟩
  · rw [search, ht]
    simp only [Option.bind_eq_bind, Option.bind_some, hu, RoutineRun.written, Option.pure_def]
    rfl
  · have hlen : (TapeReplay.encode a).length = 2 * output a + 1 := by
      cases a <;> simp [TapeReplay.encode, output, RestoreSize.vector_bits]
    rw [hlen, eval_add, eval_mul, eval_ofNat, eval_ofNat]
    omega

theorem compiled (k : ℕ) (s : Solver) :
    ∃ (cs : List ℕ) (f : Polynomial ℕ), (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, search k cs s.code (system A b) = some (TapeReplay.encode a, t) ∧
      valid A b a ∧ t + (TapeReplay.encode a).length ≤
        f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨cs, h⟩ := ClockDigits.represents s.bound
  exact ⟨cs, from_input k s cs h⟩

end FlatnessBits.ClockSearch
