/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildBudget

namespace FlatnessBits.ChildSearch
open SystemReader Polynomial

open ChildBudget (amp)

def solve := @TransferLoop.solve ChildBudget.compiled
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ 5*amp k q+2 ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  exact @TransferLoop.certified ChildBudget.compiled k

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Only the instruction subtotal is allowed to change. -/
theorem same_output :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩
    (solve n (system A b) h).map Prod.fst = (TransferSearch.solve n (system A b) h).map Prod.fst := by
  obtain ⟨_, hf⟩ := certified n
  obtain ⟨_, hg⟩ := TransferSearch.certified n
  obtain ⟨x, t, u, hx, hu, _⟩ := hf A b
  obtain ⟨y, s, v, hy, hv, _⟩ := hg A b
  have he := (Prod.mk.inj (Option.some.inj (hu.symm.trans hv))).1
  simp only [hx, hy, Option.map_some, he]

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t, ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x, ha⟩
    simp [ht, TapeReplay.encode, hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some (false :: vector z, t) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t, ht⟩ hf).elim
  | some x =>
    refine ⟨x, ⟨ha, t, ht⟩, ?_⟩
    rintro z ⟨_, u, hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.ChildSearch

namespace FlatnessBits.ChildLedger
open LiftPath ChildBatch BranchTape SystemReader TransferLedger Polynomial


/-- This applies to both a seed and a recursive batch, regardless of
whether the downstream scan stops at the first child. -/
theorem paid {k d : ℕ} (p : QueueFields.Output) (rs : Queue d)
    (h : PackedLeaf.Valid k (assembled p.1 rs)) {y : Sum Bits Bits} {c : ℕ}
    (he : process k (prepare p rs) = some (y, c)) :
    ∃ t, IndexedCode.compute (ChildBatch.machine k) (ChildPacket.input p.1 rs) =
        some (QueueReturn.wire y, t) ∧
      c = (prepare p rs).2+t+1 ∧ (QueueReturn.wire y).length < t ∧
      p.2 + 3*(ChildPacket.input p.1 rs).length + 6 ≤ (prepare p rs).2 := by
  obtain ⟨z, _, _, hz⟩ := emitted p.1 rs h
  obtain ⟨t, ht, hl, _⟩ := IndexedCode.measured hz
  have hw : (prepare p rs).1 = ChildPacket.input p.1 rs := by
    obtain ⟨_, hu, _⟩ := ChildPrep.prepared rs
    simp only [prepare, hu, WireJoin.assemble_eq, QueueOutput.assembled, ChildPacket.input]
  simp only [process, hw, ht, Option.bind_eq_bind, Option.bind_some, QueueReturn.extracted,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨t, ht, rfl, hl, ?_⟩
  have hr : (ChildPrep.rows rs).1.length < (ChildPrep.rows rs).2 := QueueReturn.writer _ rs
  rw [← hw]
  simp only [prepare, WireJoin.assemble_eq, QueueOutput.assembled, List.length_append,
    SystemFrames.frame_length]
  omega


theorem start_run [ReturnControl.Driver] (s : Input) {bs : Bits} {w : ℕ}
    (he : TransferLoop.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w)) :
    ∃ (a : Answer s.n), ∃ d y j t ws,
      DirectInitial.initial s.A s.b s.encode rfl = some (a, d) ∧
      ReturnControl.seed a.toList = some (y, j) ∧
      TransferLedger.Path s.n (QueueReturn.wire y) bs t ws ∧
      w = MarkerHeader.cost s + (d + (j+2+t)) := by
  simp only [TransferLoop.solve, DirectHeader.decoded s s.n le_rfl] at he
  rw [TransferLoop.start] at he
  split at he
  · contradiction
  · rename_i a d hd
    rw [TransferLoop.resume] at he
    split at he
    · contradiction
    · rename_i y j hj
      have hh := FrameGate.valid (ReturnControl.seed_good s a (WireStart.legal _ _ _ hd) hj)
      dsimp only at he
      rcases hv : TransferLoop.loop s.n (FrameGate.tag y).1 hh with _ | ⟨zs, t⟩ <;> rw [hv] at he
      · contradiction
      rw [VisitTransfer.tagged] at he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ws, hw⟩ := records hh hv
      rw [VisitTransfer.tagged] at hw
      exact ⟨a, d, y, j, t, ws, hd, hj, hw, rfl⟩

private theorem accumulate {l m p r u i z n o t : ℕ} (d : ℕ)
    (hs : l < m) (hl : i < u) (hc : 0 + 3 * p + 6 ≤ r) (ht : 2 * z + 8 * n + 2 * o + 2 ≤ t) :
    l + d + 3*p + (i+z) + 4*(n+1) + 2*o + 7 < m + (d + (r+u+1+2+t)) := by omega

local instance chosen : ReturnControl.Driver := ChildBudget.compiled

/-- The input to the first batch and the successive dispatch words
are jointly charged to the same run. -/
theorem trace (s : Input) {bs : Bits} {w : ℕ}
    (he : ChildSearch.solve s.n s.encode ⟨s, rfl, le_rfl⟩ = some (bs, w)) :
    ∃ (a : Answer s.n), ∃ d y u v ws,
      DirectInitial.initial s.A s.b s.encode rfl = some (a, d) ∧
      IndexedCode.compute (ChildBatch.machine s.n) (ChildPacket.input [] a.toList) =
        some (QueueReturn.wire y, u) ∧
      TransferLedger.Path s.n (QueueReturn.wire y) bs v ws ∧
      w = MarkerHeader.cost s + (d + ((prepare ([], 0) a.toList).2+u+1+2+v)) ∧
      s.encode.length + d + 3*(ChildPacket.input [] a.toList).length +
        volume (QueueReturn.wire y::ws) + 4*(ws.length+1) + 2*bs.length + 7 < w := by
  obtain ⟨a, d, y, j, t, ws, hd, hj, hw, rfl⟩ := @start_run chosen s bs w he
  rw [ChildBudget.starts] at hj
  have hq : PackedLeaf.Valid s.n (assembled [] a.toList) := by
    rw [assembled, ChildPacket.records]
    exact ⟨a.toList, rfl⟩
  obtain ⟨u, hu, rfl, hl, hc⟩ := paid ([], 0) a.toList hq (y := y) (c := j) hj
  refine ⟨a, d, y, u, t, ws, hd, hu, hw, rfl, ?_⟩
  exact accumulate d (PackedLeaf.system_paid s) hl hc (bound hw)

end FlatnessBits.ChildLedger
