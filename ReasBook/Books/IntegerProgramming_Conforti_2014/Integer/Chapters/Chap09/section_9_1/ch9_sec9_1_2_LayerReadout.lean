/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFuel

namespace FlatnessBits.LayerReadout
open BranchTape LiftPath LayerForest LayerFirst LayerFuel
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- The returned payload has its own tag. The first false bit is the
outer queue control bit and is read in one further step. -/
def Scan (rs : Queue k) (bs : Bits) (c : ℕ) :=
  Exact (QueueReturn.machine k).code (encode rs) (false :: bs) c ∧
  (false :: bs).length < c ∧ c ≤ (QueueReturn.machine k).fuel (encode rs).length ∧
  ∃! i, Origin rs bs i

theorem scanned (rs : Queue k) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready)
    {bs : Bits} {v : ℕ} (h : QueueReturn.process k (encode rs) = some (.inl bs, v)) :
    ∃ c, Scan rs bs c ∧ v = c + 1 := by
  have hv : PackedLeaf.Valid k (encode rs) := ⟨rs, rfl⟩
  obtain ⟨y, _, hy, he⟩ := QueueReturn.emitted rs hv
  obtain ⟨z, u, t, hu, ht, _⟩ := FrameCursor.scan_cost rs hv
  rw [ht] at hy
  cases hy
  obtain ⟨c, hc, hl, hb⟩ := IndexedCode.measured he
  simp only [QueueReturn.process, hc, Option.bind_eq_bind, Option.bind_some,
    QueueReturn.extracted, Option.pure_def] at h
  cases z with
  | none => cases h
  | some z =>
    cases h
    rw [IndexedCode.compute, IndexedCode.exact_run] at hc
    exact ⟨c, ⟨precise hc, hl, hb, LayerFirst.unique rs hs hr hu⟩, rfl⟩

theorem fixed {rs : Queue k} {a b : Bits} {c d : ℕ}
    (h : Scan rs a c) (g : Scan rs b d) : a = b ∧ c = d := by
  obtain ⟨e, eq⟩ := LayerFuel.unique h.1 g.1
  exact ⟨(List.cons.inj e).2, eq⟩

theorem replay_scan {rs : Queue k} {bs : Bits} {c : ℕ} (h : Scan rs bs c) :
    QueueReturn.process k (encode rs) = some (.inl bs, c + 1) := by
  have he : IndexedCode.compute (QueueReturn.machine k) (encode rs) =
      some (QueueReturn.wire (.inl bs), c) := by
    rw [IndexedCode.compute, IndexedCode.exact_run, h.1, if_pos h.2.2.1]
    rfl
  simp only [QueueReturn.process, he, Option.bind_eq_bind, Option.bind_some,
    QueueReturn.extracted, Option.pure_def]

theorem batch (rs : Queue k) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready)
    (a : QueueFields.Output) (ha : a.1 = encode rs)
    {bs : Bits} {v : ℕ} (h : ReturnBound.batch k a = some (.inl bs, v)) :
    ∃ c, Scan rs bs c ∧ v = a.2 + (c + 1) := by
  rw [ReturnBound.batch, ha] at h
  obtain ⟨⟨y, u⟩, hu, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨c, hc, rfl⟩ := scanned rs hs hr hu
  exact ⟨c, hc, rfl⟩

theorem seed (rs : Queue k) (hs : Separate rs) (hr : ∀ r ∈ rs, r.ready)
    {bs : Bits} {v : ℕ} (h : ReturnControl.seed rs = some (.inl bs, v)) :
    ∃ c, Scan rs bs c ∧ v = (PlainTape.assemble ([], 0) rs).2 + (c + 1) := by
  have ha : (PlainTape.assemble ([], 0) rs).1 = encode rs := by
    rw [PlainTape.assembled_ok, ChildBatch.assembled, ChildPacket.records]
  exact batch rs hs hr _ ha h

end FlatnessBits.LayerReadout
