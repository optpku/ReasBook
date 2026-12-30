/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedBounds

/-! Run the framed queue after the initial descent. This program returns the
sum of executed word operations. Constructing programs, evaluating fuel,
host parser control and recursive dispatch are outside that sum. -/
namespace FlatnessBits.FramedSearch
open Polynomial TapeEnd BranchTape LiftPath ResidualStorage

def resume (k : ℕ) {n : ℕ} :
    DescentResult.Result n → Option (TapeEnd.Answer n × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (xs, c) := QueueOutput.store [r] []
    let (a, t) ← FramedQueue.process n (QueueLimit.limit k).bits xs
    return (a, c + t)

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (⟨k, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume k e
  let (ys, w) := QueueWitness.emit a
  return (ys, t + u + w)

theorem serialization {k : ℕ} (r : Residual k) :
    QueueOutput.store [r] [] = (encode [r], QueueOutput.debit [r] []) ∧
      (encode [r]).length ≤ QueueOutput.debit [r] [] := by
  have hw := QueueOutput.stored [r] []
  have hb := FramedQueue.written [r] []
  rw [List.append_nil] at hw hb
  exact ⟨hw, hb⟩

/-- Exact cost identity before taking any polynomial upper bound. The original
serialization occurs once, even when the first visited node gives a witness. -/
theorem pending {k j : ℕ} {r : Residual k} {a : TapeEnd.Answer k} {u : ℕ}
    (h : ResidualSearch.resume j (.pending r) = some (a, u)) :
    let ticks := (QueueLimit.limit j).bits
    ∃ vs ls t rem, QueueLedger.History ticks [r] a t vs rem ∧
      FramedQueue.Trace ticks [r] a t vs ls ∧
      u = QueueOutput.debit [r] [] + (ticks.length + t) ∧
      resume j (.pending r) = some (a, QueueOutput.debit [r] [] + FramedQueue.cost vs ls) := by
  intro ticks
  obtain ⟨vs, rem, t, hh, _⟩ := QueueLedger.pending r j h
  obtain ⟨ls, hl⟩ := FramedQueue.replay hh
  have he := QueueLedger.execution hh
  have hn := FramedQueue.executed hl
  have hs := (serialization r).1
  refine ⟨vs, ls, t, rem, hh, hl, ?_, ?_⟩
  · rw [ResidualSearch.resume, hs] at h
    simp only [QueueBoot.exact, QueueBoot.pay, he, Option.bind_eq_bind, Option.map_some,
      Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · rw [resume, hs]
    simp only [Option.bind_eq_bind, hn, Option.bind_some, Option.pure_def]

theorem bound (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (e : DescentResult.Result k) a u,
      ResidualSearch.resume k e = some (a, u) →
      ∃ t, resume k e = some (a, t) ∧ t ≤ u + p.eval u := by
  let ticks := (QueueLimit.limit k).bits
  obtain ⟨p, hp⟩ := QueueWire.uniform k ticks.length
  refine ⟨C (CounterBits.value ticks + 1) * p, ?_⟩
  intro e a u h
  cases e with
  | infeasible | found => exact ⟨u, h, Nat.le_add_right _ _⟩
  | pending r =>
    obtain ⟨vs, ls, t, rem, hh, hl, hu, hr⟩ := pending h
    obtain ⟨v, hv, hb⟩ := FramedBounds.budget hh (p := p) hp rfl
    have eq := (Prod.mk.inj (Option.some.inj (hv.symm.trans (FramedQueue.executed hl)))).2
    subst v
    refine ⟨_, hr, ?_⟩
    rw [eval_mul, eval_C]
    have hs := (serialization r).2
    have hm : max (encode [r]).length t ≤ u := by omega
    calc
      _ ≤ QueueOutput.debit [r] [] + (t + (CounterBits.value ticks + 1) * p.eval u) :=
        Nat.add_le_add_left (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (evalMono _ hm)) _)) _
      _ ≤ _ := by omega

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {e v},
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    ∃ a t, resume k e = some (a, t) ∧ valid A b a ∧
      v + t + output a ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := ResidualSearch.process k
  obtain ⟨q, hq⟩ := bound k
  refine ⟨p + q.comp p, ?_⟩
  intro m A b e v hv
  obtain ⟨a, u, hu, ha, hb⟩ := hp A b hv
  obtain ⟨t, ht, hc⟩ := hq e a u hu
  refine ⟨a, t, ht, ha, ?_⟩
  rw [eval_add, eval_comp]
  have hm := evalMono q (show u ≤ p.eval (rational_linear_system_encoding_size A b) by omega)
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

end FlatnessBits.FramedSearch
