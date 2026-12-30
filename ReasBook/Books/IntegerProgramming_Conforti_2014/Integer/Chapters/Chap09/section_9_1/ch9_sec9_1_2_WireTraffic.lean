/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveVisits

/-! Exercise 9.10. Account for all serialized frontiers, including copied
suffixes and the empty final read. Match each visit to its preceding write. -/
namespace FlatnessBits.WireTraffic
open BranchTape LiftPath ResidualStorage TapeEnd LiveVisits
variable {k m : ℕ}

theorem input {w xs : Bits} {e : QueueDispatch.Event k} {t : ℕ}
    (h : StreamEntry.step k w xs = some (e, t)) :
    6 * w.length + 2 * xs.length + 6 ≤ t := by
  rw [StreamEntry.step] at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨⟨z, v⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  rw [WireJoin.source_eq, CursorEntry.source, QueueWire.prepared] at hv
  dsimp only [Option.bind_eq_bind, Option.pure_def] at hv
  obtain ⟨⟨_, u⟩, _, hv⟩ := Option.bind_eq_some_iff.mp hv
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨⟨o, q⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases o with
  | none =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  | some p =>
    obtain ⟨a, tail⟩ := p
    obtain ⟨⟨_, j⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega

theorem output (ts rs : Queue k) :
    WireWriter.store ts (encode rs) = (encode (ts ++ rs), QueueOutput.debit ts rs) ∧
      4 * (encode (ts ++ rs)).length + 11 ≤ QueueOutput.debit ts rs := by
  rw [WireWriter.store_eq, QueueOutput.stored]
  refine ⟨rfl, ?_⟩
  rw [show encode (ts ++ rs) = encode ts ++ encode rs by simp [encode],
    List.length_append, QueueOutput.debit]
  omega

/-- Each entry contains the actual clock and the complete queue word at
the start of a read. A successful hit ends immediately. -/
inductive Reads : Bits → Bits → TapeEnd.Answer k → ℕ → List (Bits × Bits) → Prop
  | stop {w g} (h : StreamEntry.step k w [] = some (.stop, g)) :
      Reads w [] none g [(w, [])]
  | found {w xs g z} (h : StreamEntry.step k w xs = some (.found z, g)) :
      Reads w xs (some z) g [(w, xs)]
  | next {w xs y ts z g ys d a u l}
      (h : StreamEntry.step k w xs = some (.next y ts z, g))
      (hw : WireWriter.store ts z = (ys, d))
      (r : Reads y ys a u l) :
      Reads w xs a (g + d + u) ((w, xs) :: l)

def volume (l : List (Bits × Bits)) := (l.map fun x ↦ x.1.length + x.2.length).sum

def lastRead (a : TapeEnd.Answer k) : ℕ := a.elim 1 (fun _ ↦ 0)

theorem record {w rs a t i rest} (h : Trace (k := k) w rs a t i rest) :
    ∃ l, Reads w (encode rs) a t l ∧ l.length = i + lastRead a ∧
      6 * volume l + 17 * l.length ≤ t + 4 * (encode rs).length + 11 := by
  induction h with
  | @empty w g he =>
    refine ⟨[(w, [])], .stop he, rfl, ?_⟩
    have hx := input he
    simp only [volume, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil, encode, List.flatMap_nil] at *
    omega
  | @hit w r rs g x he hx =>
    refine ⟨[(w, encode (r :: rs))], .found he, rfl, ?_⟩
    have hb := input he
    simp only [volume, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    omega
  | @next w y r rs ts g a u i rest he hd hm hl h ih =>
    obtain ⟨l, hr, hi, hb⟩ := ih
    obtain ⟨hw, hc⟩ := output ts rs
    have hg := input he
    refine ⟨(w, encode (r :: rs)) :: l, .next he hw hr, ?_, ?_⟩
    · rw [List.length_cons, hi]; omega
    · rw [show volume ((w, encode (r :: rs)) :: l) =
          (w.length + (encode (r :: rs)).length) + volume l from rfl, List.length_cons]
      omega

def History : DescentResult.Result k → TapeEnd.Answer k → ℕ → ℕ →
    List (Bits × Bits) → Prop
  | .pending r, a, u, i, l =>
    ∃ w d xs c t, QueueDebit.initial k = (w, d) ∧ WireWriter.store [r] [] = (xs, c) ∧
      Reads w xs a t l ∧ u = c + t + d ∧ l.length = i + lastRead a
  | _, _, u, i, l => u = 0 ∧ i = 0 ∧ l = []

/-- In a pending execution the initial write and the writes after all
nonterminal events account for every frontier in the list exactly once. -/
theorem conservation {e : DescentResult.Result k} {a u i} (h : Account e a u i) :
    ∃ l, History e a u i l ∧ l.length ≤ i + 1 ∧
      6 * volume l + 17 * l.length + LiveSearch.charge e ≤ u := by
  cases e with
  | infeasible | found =>
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨[], ⟨rfl, rfl, rfl⟩, by decide, by simp [volume, LiveSearch.charge]⟩
  | pending r =>
    obtain ⟨t, rest, ht, _, _, hu⟩ := h
    obtain ⟨l, hl, hi, hb⟩ := record ht
    obtain ⟨hc, hw⟩ := output [r] []
    rw [List.append_nil] at hc hw
    have hd : lastRead a ≤ 1 := by cases a <;> simp [lastRead]
    refine ⟨l, ⟨_, _, _, _, t, QueueDebit.written k, hc, hl, ?_, hi⟩, by omega, ?_⟩
    · omega
    · rw [LiveSearch.charge]; omega

open Polynomial

/-- One input and one output. The list and all of its costs are evidence
about the actual recursion, with no runtime construction of a log. -/
theorem textbook (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ e d a u i l, DescentInput.run (system A b) = some (⟨k, e⟩, d) ∧
      History e a u i l ∧ l.length ≤ i + 1 ∧ i ≤ FrontierWeight.weight k ∧
      TapeEnd.valid A b a ∧
      LiveSearch.run (system A b) =
        some (TapeReplay.encode a, d + u + (WireWriter.witness a).2) ∧
      6 * volume l + 17 * l.length + LiveSearch.charge e ≤ u ∧
      d + u + (WireWriter.witness a).2 + (TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := LiveVisits.textbook k
  refine ⟨p, ?_⟩
  intro m A b
  obtain ⟨e, d, a, u, i, he, ha, hi, hv, hr, hb⟩ := hp A b
  obtain ⟨l, hl, hn, hc⟩ := conservation ha
  refine ⟨e, d, a, u, i, l, he, hl, hn, hi, hv, ?_, hc, ?_⟩
  · rw [WireWriter.witness_eq]; exact hr
  · rw [WireWriter.witness_eq]; exact hb

end FlatnessBits.WireTraffic
