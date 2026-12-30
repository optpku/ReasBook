/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCells

namespace FlatnessBits.LayerProbe
open BranchTape LayerCells
open ResidualStorage (encode)
variable {k : ℕ}

def machine (k : ℕ) :=
  let lookup := LayerCells.unpack.seq (PathLeaf.machine k)
  BitRoutine.duplicate.seq ((BitRoutine.head true lookup).seq QueueReturn.unpack)

def output (rs : Queue k) (y : Sum Bits Bits) :=
  match y with
  | .inl bs => false :: bs
  | .inr _ => true :: pack rs

theorem probe (rs : Queue k) {y : Sum Bits Bits} {v : ℕ}
    (h : QueueReturn.process k (encode rs) = some (y, v)) :
    (machine k).Emits (pack rs) (output rs y) := by
  have hv : PackedLeaf.Valid k (encode rs) := ⟨rs, rfl⟩
  obtain ⟨z, _, _, hz, hs, _⟩ := FrameCursor.scan_cost rs hv
  obtain ⟨_, hp⟩ := PathLeaf.certified k
  obtain ⟨a, _, _, ha, hc, _⟩ := hp rs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hz))
  obtain ⟨_, _, hr, he⟩ := QueueReturn.emitted rs hv
  rw [hs] at hr
  cases hr
  obtain ⟨_, hu, _⟩ := IndexedCode.measured he
  simp only [QueueReturn.process, hu, Option.bind_eq_bind, Option.bind_some,
    QueueReturn.extracted, Option.pure_def] at h
  cases h
  rw [IndexedCode.compute, IndexedCode.exact_run] at hc
  have hh := BitRoutine.first true (pack rs) (BitRoutine.chain
    (a := LayerCells.unpack) (b := PathLeaf.machine k) ⟨_, unframed rs⟩ ⟨_, hc⟩)
  refine BitRoutine.chain (BitRoutine.dup _) (BitRoutine.chain hh ?_)
  cases a with
  | none => exact QueueReturn.absent _
  | some x => exact QueueReturn.found (vector x) _

theorem hit {rs : Queue k} {bs : Bits} {c : ℕ} (h : LayerReadout.Scan rs bs c) :
    (machine k).Emits (pack rs) (false :: bs) :=
  probe rs (LayerReadout.replay_scan h)

theorem miss {rs : Queue k} {c : ℕ} (h : LayerOutgoing.Miss k (encode rs) c) :
    (machine k).Emits (pack rs) (true :: pack rs) := by
  have he : IndexedCode.compute (QueueReturn.machine k) (encode rs) =
      some (QueueReturn.wire (.inr (encode rs)), c) := by
    rw [IndexedCode.compute, IndexedCode.exact_run, h.1, if_pos h.2.2]
    rfl
  have hp : QueueReturn.process k (encode rs) = some (.inr (encode rs), c + 1) := by
    simp only [QueueReturn.process, he, Option.bind_eq_bind, Option.bind_some,
      QueueReturn.extracted, Option.pure_def]
  exact probe rs hp

end FlatnessBits.LayerProbe
