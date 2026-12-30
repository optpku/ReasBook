/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitBackMap
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitFields
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemStream

/-! Re-emit a decoded rational system in textbook order. The main path
uses a single program, including field traversal and output concatenation.
Input preparation from host arrays remains external. The independent
entry and vector routines below are retained for their callers. -/
namespace FlatnessBits.EmitSystem
open SystemReader EmitBackMap Polynomial

def entry (q : ℚ) : Option (Bits × ℕ) :=
  let w := EncodingSize.rational q
  EmitFields.run ⟨decide (q.num < 0), Binary.word w q.num.natAbs, Binary.word w q.den⟩

def vector {n : ℕ} (v : Fin n → ℚ) := collect n fun j ↦ entry (v j)

def run (s : Input) : Option (Bits × ℕ) :=
  MagnitudeStream.emit (SystemStream.input s)

theorem entry_spec (q : ℚ) :
    ∃ t, entry q = some (rational q, t) ∧ t ≤ 30 * (rational q).length := by
  let w := EncodingSize.rational q
  have ha : EncodingSize.integer q.num ≤ w := by
    simp only [w, EncodingSize.integer_eq, EncodingSize.rational_eq]
    omega
  have hd : q.den.size + 1 ≤ w := by
    rw [show w = _ from EncodingSize.rational_eq q]
    omega
  have he := EmitFields.execution w q.num q.den ha hd q.den_nz
  have hb := EmitFields.bound w q.num q.den ha hd q.den_nz
  rw [Rat.num_divInt_den] at he
  simp only [WordReduce.raw, q.reduced.gcd_eq_one, Nat.div_one] at he
  refine ⟨_, he, hb.trans ?_⟩
  rw [rational_length]
  unfold w
  omega

private theorem collect_linear {α : Type} {n : ℕ} (v : Fin n → α)
    (f : α → Option (Bits × ℕ)) (enc : α → Bits)
    (h : ∀ a, ∃ t, f a = some (enc a, t) ∧ t ≤ 30 * (enc a).length) :
    ∃ t, collect n (fun i ↦ f (v i)) = some ((List.ofFn v).flatMap enc, t) ∧
      t ≤ 30 * ((List.ofFn v).flatMap enc).length := by
  induction n with
  | zero => exact ⟨0, by simp [collect], by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, bt⟩ := h (v 0)
    obtain ⟨u, hu, bu⟩ := ih (fun i ↦ v i.succ)
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append]
    refine ⟨t + u, ?_, by omega⟩
    rw [collect, ht, hu]
    rfl

theorem vector_spec {n : ℕ} (v : Fin n → ℚ) :
    ∃ t, vector v = some (rationals v, t) ∧ t ≤ 30 * (rationals v).length :=
  collect_linear v entry rational entry_spec

theorem linear (s : Input) : ∃ t, run s = some (s.encode, t) ∧ t ≤ 30 * s.encode.length := by
  exact ⟨_, SystemStream.execution s, (SystemStream.linear s).trans (by omega)⟩

theorem polynomial : ∃ p : Polynomial ℕ, ∀ s : SystemReader.Input,
    ∃ t, run s = some (s.encode, t) ∧ t ≤ p.eval s.encode.length := by
  refine ⟨30 * X, fun s ↦ ?_⟩
  simpa only [eval_mul, eval_X, eval_ofNat] using linear s

end FlatnessBits.EmitSystem
