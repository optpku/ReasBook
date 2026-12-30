/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildRate

namespace FlatnessBits.ChildBudget
open ChildPacket ChildBatch BranchTape LiftPath SystemReader
variable {k : ℕ}

theorem start_cost (rs : Queue k) : ∃ y t u,
    FrameCursor.seed rs = some (y, t) ∧ start rs = some (y, u) ∧ u ≤ amp k t := by
  have he : (WireWriter.collect WireWriter.item rs).1 = assembled [] rs := by
    obtain ⟨_, h, _⟩ := QueueOutput.certified rs
    unfold QueueOutput.emit at h
    rw [WireWriter.collect_eq, WireWriter.item_eq, h, assembled, records]
  have hv : PackedLeaf.Valid k (WireWriter.collect WireWriter.item rs).1 := by
    rw [he, assembled, records]
    exact ⟨rs, rfl⟩
  exact compare ([], 0) rs (fun _ ↦ rfl) (by decide) _ hv he (QueueReturn.writer _ _)

theorem prefix_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    let p := prefixWord k s xs h rs
    (rs = [] → p.1 = []) ∧ p.2 ≤ 2*p.1.length+1 ∧
      (PathCursor.emit k s xs h rs).1 = assembled p.1 rs := by
  obtain ⟨p, tail, hx⟩ := h
  let r : Residual k := ⟨s, none, p⟩
  let stack : Retained.Raw r := ⟨xs, tail, hx⟩
  obtain ⟨t, ht, _⟩ := PathCarry.written r stack rs
  have hw : PathCursor.emit k s xs ⟨p, tail, hx⟩ rs =
      (ResidualStorage.encode (rs.map (PathJoin.attach p)), t) := ht
  subst xs
  cases rs with
  | nil => rw [hw];exact ⟨fun _ ↦ rfl, Nat.zero_le _, rfl⟩
  | cons a rs =>
    simp only [prefixWord, PathSlice.exact, hw, assembled, attached, ResidualPath.length]
    exact ⟨by simp, by omega, True.intro⟩

theorem children_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (rs : Queue s.n) : ∃ y t u, FrameCursor.batch k s xs h rs = some (y, t) ∧
      children k s xs h rs = some (y, u) ∧ u ≤ amp k t := by
  obtain ⟨hn, ht, he⟩ := prefix_cost s xs h rs
  exact compare _ rs hn ht _ (PathCursor.valid s xs h rs) he
    (QueueReturn.writer (PathCursor.item k s xs h) rs)

abbrev compiled : ReturnControl.Driver where
  batch := ReturnBound.batch
  point := PointReturn.point
  amp := amp
  basic := fun n t ↦ (ReturnBound.basic n t).trans (widen n t)
  super := super
  composition := composition
  batch_cost := by
    intro n a h hl
    obtain ⟨y, t, c, hy, hc, hb⟩ := ReturnBound.batch_cost a h hl
    exact ⟨y, t, c, hy, hc, hb.trans (widen n _)⟩
  point_cost := by
    intro n v bs h
    obtain ⟨he, hb⟩ := ReturnBound.point_cost n v bs h
    exact ⟨he, hb.trans (widen n _)⟩
  writers := some ⟨start, children, start_cost, children_cost⟩

theorem starts (rs : Queue k) :
    @ReturnControl.seed compiled k rs = start rs := rfl

theorem expands (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    @ReturnControl.batch compiled k s xs h rs = children k s xs h rs := rfl

end FlatnessBits.ChildBudget
