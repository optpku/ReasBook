/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorSearch

/-! Reconcile both measured executions from the original input to the
emitted certificate. The control cost and savings are fixed by the actual
pending queue trace. Both vanish on direct answers. -/
namespace FlatnessBits.CursorBalance
open Polynomial LiftPath TapeEnd
variable {k : ℕ}

def history (e : DescentResult.Result k) (a : TapeEnd.Answer k) (t u c s : ℕ) : Prop :=
  match e with
  | .infeasible | .found _ => t = 0 ∧ u = 0 ∧ c = 0 ∧ s = 0
  | .pending r => ∃ t₀ u₀,
      CursorQueue.Trace (QueueLimit.limit k).bits [r] a t₀ u₀ c s ∧
      t = QueueOutput.debit [r] [] + t₀ ∧ u = QueueOutput.debit [r] [] + u₀

theorem account {e : DescentResult.Result k} {a : TapeEnd.Answer k} {t : ℕ}
    (h : SelectiveSearch.resume k e = some (a, t)) :
    ∃ u c s, CursorSearch.resume k e = some (a, u) ∧ history e a t u c s ∧
      u + s = t + c ∧ c ≤ CursorSearch.overhead k := by
  cases e with
  | infeasible | found =>
    have ht := (Prod.mk.inj (Option.some.inj h)).2
    exact ⟨t, 0, 0, h, ⟨ht.symm, ht.symm, rfl, rfl⟩, rfl, Nat.zero_le _⟩
  | pending r =>
    have hw := (FramedSearch.serialization r).1
    rw [SelectiveSearch.resume, hw] at h
    obtain ⟨⟨b, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    have hm := (CursorQueue.simulation k (QueueLimit.limit k).bits [r]).proof
    rw [hv, CursorQueue.Result] at hm
    obtain ⟨j, c, s, hj, htrace⟩ := hm
    obtain ⟨hb, hc⟩ := CursorQueue.balance htrace
    rw [CounterBits.bits] at hc
    refine ⟨QueueOutput.debit [r] [] + j, c, s, ?_, ⟨v, j, htrace, rfl, rfl⟩, ?_, hc⟩
    · simp only [CursorSearch.resume, hw, Option.bind_eq_bind, Option.bind_some, hj,
        Option.pure_def]
    · dsimp only
      omega

theorem textbook (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ e a d w t u c s,
      DescentInput.run (system A b) = some (⟨k, e⟩, d) ∧
      QueueWitness.emit a = (TapeReplay.encode a, w) ∧ valid A b a ∧
      SelectiveSearch.run (system A b) = some (TapeReplay.encode a, d + t + w) ∧
      CursorSearch.run (system A b) = some (TapeReplay.encode a, d + u + w) ∧
      history e a t u c s ∧ d + u + w + s = d + t + w + c ∧
      c ≤ CursorSearch.overhead k ∧
      d + u + w + s + (TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size A b) + CursorSearch.overhead k := by
  obtain ⟨p, hp⟩ := SelectiveSearch.certified k
  obtain ⟨_, hd⟩ := DescentInput.textbook k
  obtain ⟨_, hr⟩ := SelectiveSearch.process k
  refine ⟨p, ?_⟩
  intro m A b
  obtain ⟨e, d, he, _⟩ := hd A b
  obtain ⟨a, t, ht, ha, _⟩ := hr A b he
  obtain ⟨u, c, s, hu, hh, hb, hc⟩ := account ht
  obtain ⟨w, hw, _⟩ := QueueWitness.written a
  have ho : SelectiveSearch.run (system A b) = some (TapeReplay.encode a, d+t+w) := by
    simp only [SelectiveSearch.run, he, Option.bind_eq_bind, Option.bind_some, ht, hw,
      Option.pure_def]
  refine ⟨e, a, d, w, t, u, c, s, he, hw, ha, ho, ?_, hh, by omega, hc, ?_⟩
  · simp only [CursorSearch.run, he, Option.bind_eq_bind, Option.bind_some, hu, hw, Option.pure_def]
  · obtain ⟨a', v, hv, _, _, hvb⟩ := hp A b
    obtain ⟨heq, heq'⟩ := Prod.mk.inj (Option.some.inj (hv.symm.trans ho))
    rw [heq, heq'] at hvb
    omega

end FlatnessBits.CursorBalance
