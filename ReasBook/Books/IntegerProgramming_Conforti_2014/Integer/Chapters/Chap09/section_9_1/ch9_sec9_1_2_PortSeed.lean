/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBound

namespace FlatnessBits.PortSeed
open BranchTape LiftPath LayerCells LayerBoot
open ResidualStorage (encode record)
variable {k n : ℕ} {q : Polynomial ℕ} {a : Answer k} {x : Bits}

theorem writeTime (a : Answer k) :
    (write a).2 ≤ 3 * (encode a.toList).length + 3 := by
  cases a with
  | none => rw [write, RoutineRun.attached]; exact Nat.le_succ _
  | some r =>
    rw [write, QueueFields.framed_spec]
    simp [ResidualStorage.encode]

theorem seed (hq : ∀ l, q.eval l = (LayerProbe.machine k).fuel l)
    (h : (LayerProbe.machine k).Emits (pack a.toList) x) (hn : (encode a.toList).length ≤ n) :
    ∃ v, probe a = some (x, (write a).2 + v) ∧
      LayerFuel.Exact (LayerProbe.machine k).code (pack a.toList) x v ∧
      (write a).2 + v ≤ 3 * n + 3 + q.eval (3 * n) := by
  obtain ⟨v, hv, _, hb⟩ := IndexedCode.measured h
  refine ⟨v, ?_, ?_, ?_⟩
  · simp only [probe, written, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · rw [IndexedCode.compute, IndexedCode.exact_run] at hv
    exact LayerFuel.precise hv
  · rw [← hq] at hb
    exact Nat.add_le_add ((writeTime a).trans (by omega))
      (hb.trans (evalMono q ((LayerCells.bound _).trans (by omega))))

theorem early (hq : ∀ l, q.eval l = (LayerProbe.machine k).fuel l)
    (ha : Known a) {c : ℕ} (hs : LayerReadout.Scan a.toList x c)
    (hn : (encode a.toList).length ≤ n) (hl : x.length ≤ n) :
    ∃ t, LayerBoot.run a ha = some (x, t) ∧ t ≤ 5 * n + 6 + q.eval (3 * n) := by
  obtain ⟨v, he, _, hb⟩ := seed hq (LayerProbe.hit hs) hn
  rw [restored ha he]
  simp only [resume, TagReader.tag_cons, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true,
    ↓reduceIte, RoutineRun.attached, List.nil_append, List.length_nil,
    Option.pure_def, Option.map_some]
  exact ⟨_, rfl, by omega⟩

end FlatnessBits.PortSeed
