/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerExitUnique

namespace FlatnessBits.LayerOutgoing
open BranchTape LiftPath LayerChild LayerInvoice
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def Miss (k : ℕ) (x : Bits) (c : ℕ) :=
  LayerFuel.Exact (QueueReturn.machine k).code x (true :: x) c ∧
    (true :: x).length < c ∧ c ≤ (QueueReturn.machine k).fuel x.length

theorem miss (rs : Queue k) (a : QueueFields.Output) (ha : a.1 = encode rs)
    {bs : Bits} {v : ℕ} (h : ReturnBound.batch k a = some (.inr bs, v)) :
    bs = a.1 ∧ ∃ c, Miss k bs c ∧ v = a.2 + (c + 1) := by
  rw [ReturnBound.batch, ha] at h
  obtain ⟨y, _, _, he⟩ := QueueReturn.emitted rs ⟨rs, rfl⟩
  obtain ⟨c, hc, hl, hb⟩ := IndexedCode.measured he
  simp only [QueueReturn.process, hc, Option.bind_eq_bind, Option.bind_some,
    QueueReturn.extracted, Option.pure_def, Option.map_some] at h
  cases y with
  | some y => cases h
  | none =>
    cases h
    rw [IndexedCode.compute, IndexedCode.exact_run] at hc
    exact ⟨ha.symm, c, ⟨LayerFuel.precise hc, hl, hb⟩, rfl⟩

def initial (rs : Queue k) := (PlainTape.assemble ([], 0) rs).2

theorem seed_size (rs : Queue k) : 3 * (encode rs).length + 6 ≤ initial rs := by
  have h := (PlainTape.linear ([], 0) rs (by simp) (by simp)).2.1
  simp only [ChildBatch.assembled, ChildPacket.records] at h
  unfold initial
  omega

theorem seed (rs : Queue k) {v : ℕ}
    (h : ReturnControl.seed rs = some (.inr (encode rs), v)) :
    ∃ c, Miss k (encode rs) c ∧ v = initial rs + (c + 1) := by
  have ha : (PlainTape.assemble ([], 0) rs).1 = encode rs := by
    rw [PlainTape.assembled_ok, ChildBatch.assembled, ChildPacket.records]
  exact (miss rs _ ha h).2

structure Pass where
  tape : Bits
  write : ℕ
  scan : ℕ

def Pass.charge (a : Pass) := a.write + (a.scan + 1)
def Pass.volume (a : Pass) := a.tape.length

def Checked (k : ℕ) (a : Pass) :=
  Miss k a.tape a.scan ∧ 3 * a.volume + 6 ≤ a.write ∧ a.write ≤ 32 * a.volume + 17

def Issued (r : Residual k) (rs : Queue k) (p : Parts) (a : Pass) :=
  Details r rs a.tape p ∧ Checked k a ∧ p.batch = a.charge

theorem split_batch {r : Residual k} {rs : Queue k} {ys : Bits} {p : Parts}
    (h : Details r rs ys p) : ∃ a : Pass, a.tape = ys ∧ Issued r rs p a := by
  have saved := h
  obtain ⟨d, _, vs, _, _, _, _, _, _, _, hb⟩ := h
  obtain ⟨he, hl, hu⟩ := written r (encode rs) vs
  obtain ⟨eq, c, hc, hs⟩ := miss _ _ he hb
  subst ys
  exact ⟨⟨_, (writer r (encode rs) vs).2, c⟩, rfl, saved, ⟨hc, hl, hu⟩, hs⟩

end FlatnessBits.LayerOutgoing
