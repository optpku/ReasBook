/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TapeEnd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AnswerWriter

/-! Link the original input to the outcome of a complete legal sequence.
The certificate data enter separately and are not derived from a choice
function. Correctness is claimed only for sequences certified in Prop.
This evaluator does not validate geometric certificates on untrusted data. -/
namespace FlatnessBits.TapeReplay
open BranchTape Polynomial
open TapeEnd (valid output extra)
variable {k m : ℕ}

structure Plan where
  directions : Tape
  witness : Option Direction

def volume (p : Plan) := TapeCost.volume p.directions + extra p.witness

def resume (p : Plan) : DescentResult.Result k → Option (TapeEnd.Answer k × ℕ)
  | .infeasible => some (none, 0)
  | .found x => some (some x, 0)
  | .pending r => do
    let (y, t) ← play p.directions [r]
    let (a, u) ← TapeEnd.finish y p.witness
    return (a, t + u)

inductive Legal : DescentResult.Result k → Plan → Prop
  | infeasible : Legal .infeasible ⟨[], none⟩
  | found (x) : Legal (.found x) ⟨[], none⟩
  | pending {r : LiftPath.Residual k} {xs y t z}
      (h : Trace [r] xs y t) (hz : TapeEnd.Legal y z) : Legal (.pending r) ⟨xs, z⟩

theorem exists_plan (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    (e : DescentResult.Result k) (h : DescentResult.sound A b e) : ∃ p, Legal e p := by
  cases e with
  | infeasible => exact ⟨_, .infeasible⟩
  | found x => exact ⟨_, .found x⟩
  | pending r =>
    have hl : live [r] := by
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨h.2.2.1.1, h.1⟩
    obtain ⟨_, _, _, _, ht, he⟩ := TapeEnd.exists_trace [r] hl
    exact ⟨_, .pending ht he⟩

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem complete (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) {e v p},
    DescentInput.run (system A b) = some (⟨k, e⟩, v) →
    Legal e p →
    ∃ a t, resume p e = some (a, t) ∧ valid A b a ∧
      p.directions.length ≤ FrontierWeight.weight k ∧
      v + t + output a + volume p ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := DescentReplay.cost k
  obtain ⟨q, hq⟩ := TapeCost.from_input k
  obtain ⟨s, hs⟩ := TapeEnd.certified k
  refine ⟨p + (q + s.comp q), ?_⟩
  intro m A b e v w hv h
  have he := hp A b e v hv
  have ha := DescentInput.valid A b hv
  rw [eval_add, eval_add, eval_comp]
  cases h with
  | infeasible =>
    exact ⟨none, 0, rfl, ha, Nat.zero_le _, he.trans (Nat.le_add_right _ _)⟩
  | found x =>
    exact ⟨some x, 0, rfl, ha, Nat.zero_le _, he.trans (Nat.le_add_right _ _)⟩
  | @pending r xs y u z h hz =>
    obtain ⟨hu, hc, hl, hb⟩ := hq A b hv h
    obtain ⟨a, t, ht, hx, bt⟩ := hs A b hc hz
    refine ⟨a, u + t, ?_, hx, hl, ?_⟩
    · rw [resume]
      refine feed hu ?_
      exact feed ht rfl
    · have hy := bt.trans (evalMono s (show BranchStep.payload y ≤
          q.eval (rational_linear_system_encoding_size A b) by omega))
      change v + (u + t) + output a + (TapeCost.volume xs + extra z) ≤ _
      omega

def encode (a : TapeEnd.Answer k) : Bits := a.elim [true] (fun x ↦ false :: vector x)

def run (xs : Bits) (p : Plan) : Option (Bits × ℕ) := do
  let (⟨_, e⟩, t) ← DescentInput.run xs
  let (a, u) ← resume p e
  let (ys, w) ← AnswerWriter.run a
  return (ys, t + u + w)

def accepted (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) (p : Plan) :=
  ∃ e t, DescentInput.run (system A b) = some (⟨k, e⟩, t) ∧ Legal e p

theorem nonempty (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) :
    ∃ p, accepted A b p := by
  obtain ⟨_, hp⟩ := DescentInput.textbook k
  obtain ⟨e, t, ht, he, _⟩ := hp A b
  obtain ⟨p, h⟩ := exists_plan A b e he
  exact ⟨p, e, t, ht, h⟩

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) (p : Plan),
    accepted A b p →
    ∃ a t, run (system A b) p = some (encode a, t) ∧ valid A b a ∧
      p.directions.length ≤ FrontierWeight.weight k ∧
      t + volume p + (encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q, hq⟩ := complete k
  refine ⟨7 * q + 4, ?_⟩
  intro m A b p h
  obtain ⟨e, t, ht, he⟩ := h
  obtain ⟨a, u, hu, ha, hl, hb⟩ := hq A b ht he
  refine ⟨a, t + u + (4 * output a + 3), ?_, ha, hl, ?_⟩
  · rw [run]
    refine feed ht ?_
    refine feed hu ?_
    exact feed (AnswerWriter.execution a) rfl
  · have hlen : (encode a).length = 2 * output a + 1 := by
      cases a <;> simp [encode, output, RestoreSize.vector_bits]
    rw [hlen, eval_add, eval_mul, eval_ofNat, eval_ofNat]
    omega

end FlatnessBits.TapeReplay
