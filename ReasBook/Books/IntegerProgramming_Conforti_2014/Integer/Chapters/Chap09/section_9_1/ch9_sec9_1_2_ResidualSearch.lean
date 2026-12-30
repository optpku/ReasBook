/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueBoot
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueWitness

/-! Exercise 9.10 on the original system. The initial countdown
uses the fixed dimension. No solver or certificate is supplied by
the caller. The subtotal does not include all host control or data preparation. -/
namespace FlatnessBits.ResidualSearch
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial TapeEnd

def resume (k : ℕ) {n : ℕ} :
    DescentResult.Result n → Option (TapeEnd.Answer n × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (xs,c) := QueueOutput.store [r] []
    let (a, u) ← QueueBoot.process n (QueueLimit.limit k).bits xs
    return (a, c + u)

def search (k : ℕ) (xs : Bits) :
    Option (Bits × ℕ) := do
  let (⟨_, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume k e
  let (ys, w) := QueueWitness.emit a
  return (ys, t + u + w)

theorem process (k : ℕ) :
    ∃ f : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {e v},
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    ∃ a t, resume k e = some (a, t) ∧ valid A b a ∧
      v + t + output a ≤ f.eval (rational_linear_system_encoding_size A b) := by
  let w := (QueueLimit.limit k).bits.length
  obtain ⟨p, hp⟩ := ResidualQueue.certified k w
  obtain ⟨q, hq⟩ := DescentReplay.cost k
  let visits := 4 * QueueLimit.limit k + 3
  let extra := C (w + visits) + (QueueOutput.budget k).comp (q + 1)
  refine ⟨q + (extra + (iter p (weight k)).comp (q + 1)), ?_⟩
  intro m A b e v ht
  have h := DescentInput.valid A b ht
  have hb := hq A b e v ht
  rw [eval_add, eval_add, eval_comp, eval_add (p := q) (q := 1), eval_one]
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
    obtain ⟨a, u, hu, ha, hu'⟩ := hp A b _ [r] le_rfl hl
      (PendingBranch.start A b h.2.2.1) hi
    obtain ⟨v',hv',_,hv⟩ := QueueGuard.cost hu
    rw [CounterBits.bits] at hv
    let c := QueueOutput.debit [r] []
    refine ⟨a, c + (w + v'), ?_, ha, ?_⟩
    · have he := QueueOutput.stored [r] []
      rw [List.append_nil] at he
      change QueueOutput.store [r] [] = (_,c) at he
      rw [resume, he]
      simp only [QueueBoot.exact, QueueBoot.pay, Option.bind_eq_bind, hv', Option.map_some,
        Option.bind_some, Option.pure_def, w]
    · change v + r.costSize ≤ _ at hb
      have hle : storage [r] ≤ q.eval (rational_linear_system_encoding_size A b) + 1 := by
        rw [cons]
        have : storage ([] : Queue k) = 0 := rfl
        omega
      have hc : w + visits + c ≤ extra.eval (rational_linear_system_encoding_size A b) := by
        unfold extra
        rw [eval_add,eval_C,eval_comp,eval_add,eval_one]
        have hcost := QueueOutput.charge [r] []
        rw [List.append_nil] at hcost
        exact Nat.add_le_add_left (hcost.trans (evalMono _ hle)) _
      have he := hu'.trans (QueuePolynomial.mono p (initial r) hle)
      unfold visits at hc
      omega

theorem from_input (k : ℕ) :
    ∃ f : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, search k (system A b) = some (TapeReplay.encode a, t) ∧
      valid A b a ∧ t + (TapeReplay.encode a).length ≤
        f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := process k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  refine ⟨p + (SignedVectorWriter.budget.comp (2*p+1) + (2*p+1)), ?_⟩
  intro m A b
  obtain ⟨e, t, ht, _⟩ := hd A b
  obtain ⟨a, u, hu, ha, hb⟩ := hp A b ht
  obtain ⟨w,hw,_,hw'⟩ := QueueWitness.written a
  refine ⟨a,t+u+w,?_,ha,?_⟩
  · rw [search,ht]
    simp only [Option.bind_eq_bind,Option.bind_some,hu,hw,Option.pure_def]
  · have hl : (TapeReplay.encode a).length ≤
        (2*p+1).eval (rational_linear_system_encoding_size A b) := by
      rw [QueueWitness.length,eval_add,eval_mul,eval_ofNat,eval_one]
      omega
    rw [eval_add,eval_add,eval_comp,Nat.add_assoc (t+u)]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
      (Nat.add_le_add (hw'.trans (evalMono _ hl)) hl)

end FlatnessBits.ResidualSearch
