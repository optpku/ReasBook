/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowBatch

namespace FlatnessBits.LowBatch
open BranchTape SystemReader LowPacket
open ChildBatch (assembled)
open QueueFields (Output)
open ChildBudget (amp rate mono)
variable {k d : ℕ}

private theorem next_fuel {a b : BitRoutine} (c : BitRoutine) (he : a.fuel = b.fuel) :
    (a.seq c).fuel = (b.seq c).fuel := by
  funext x
  simp only [BitRoutine.seq, he]

/-- The same fuel expression is valid for the new program. Only
the measured count, not this expression, is added to the subtotal. -/
theorem fuel (k : ℕ) : (machine k).fuel = (ChildBatch.machine k).fuel :=
  next_fuel (QueueReturn.machine k) (next_fuel ChildStream.machine
    (show LowField.machine.tail.fuel = ChildFormat.machine.tail.fuel from rfl))

theorem timed (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1) (h : PackedLeaf.Valid k (assembled p.1 rs)) :
    ∃ y t u, FrameCursor.scan k (assembled p.1 rs) h = some (y, t) ∧
      let z := PackedLeaf.package (assembled p.1 rs) y
      IndexedCode.compute (machine k) (input p.1 rs) = some (QueueReturn.wire z, u) ∧
      process k (prepare p rs) = some (z, (prepare p rs).2+u+1) ∧
      (QueueReturn.wire z).length < u ∧
      (prepare p rs).2+u+1 ≤ rate k (assembled p.1 rs).length := by
  obtain ⟨y, t, hs, he⟩ := emitted p.1 rs h
  obtain ⟨u, hu, hl, hb⟩ := IndexedCode.measured he
  have hw := (prepared p rs).1
  have ⟨a, b⟩ := debit p rs hn ht
  obtain ⟨f, hf⟩ := (machine k).polynomial
  have hfuel := evalMono f (size p.1 rs hn)
  rw [hf, hf, fuel] at hfuel
  rw [fuel] at hb
  refine ⟨y, t, u, hs, hu, ?_, hl, ?_⟩
  · simp only [process, hw, hu, Option.bind_eq_bind, Option.bind_some, QueueReturn.extracted,
      Option.pure_def]
  · unfold rate
    omega

theorem compare (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = []) (ht : p.2 ≤ 2 * p.1.length + 1)
    (a : Output) (h : PackedLeaf.Valid k a.1) (ha : a.1 = assembled p.1 rs)
    (hl : a.1.length < a.2) :
    ∃ y t c, (FrameCursor.scan k a.1 h).map (fun b ↦ (PackedLeaf.package a.1 b.1, a.2+b.2)) =
      some (y, t) ∧ process k (prepare p rs) = some (y, c) ∧ c ≤ amp k t := by
  obtain ⟨xs, v⟩ := a
  dsimp only at ha
  subst xs
  obtain ⟨y, t, u, hs, _, hc, _, hb⟩ := timed p rs hn ht h
  refine ⟨_, v+t, _, ?_, hc, ?_⟩
  · dsimp only at hs ⊢
    rw [hs];rfl
  · have hlv : (assembled p.1 rs).length < v := hl
    exact (hb.trans (mono k (show (assembled p.1 rs).length ≤ v+t by omega))).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < v+t))

theorem start_cost (rs : Queue k) : ∃ y t u,
    FrameCursor.seed rs = some (y, t) ∧ start rs = some (y, u) ∧ u ≤ amp k t := by
  have he : (WireWriter.collect WireWriter.item rs).1 = assembled [] rs := by
    obtain ⟨_, h, _⟩ := QueueOutput.certified rs
    unfold QueueOutput.emit at h
    rw [WireWriter.collect_eq, WireWriter.item_eq, h, assembled, ChildPacket.records]
  have hv : PackedLeaf.Valid k (WireWriter.collect WireWriter.item rs).1 := by
    rw [he, assembled, ChildPacket.records]
    exact ⟨rs, rfl⟩
  exact compare ([], 0) rs (fun _ ↦ rfl) (by decide) _ hv he (QueueReturn.writer _ _)

theorem children_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (rs : Queue s.n) : ∃ y t u, FrameCursor.batch k s xs h rs = some (y, t) ∧
      children k s xs h rs = some (y, u) ∧ u ≤ amp k t := by
  obtain ⟨hn, ht, he⟩ := ChildBudget.prefix_cost s xs h rs
  exact compare _ rs hn ht _ (PathCursor.valid s xs h rs) he
    (QueueReturn.writer (PathCursor.item k s xs h) rs)

abbrev compiled : ReturnControl.Driver :=
  { ChildBudget.compiled with writers := some ⟨start, children, start_cost, children_cost⟩ }

theorem starts (rs : Queue k) :
    @ReturnControl.seed compiled k rs = start rs := rfl

theorem expands (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    @ReturnControl.batch compiled k s xs h rs = children k s xs h rs := rfl

end FlatnessBits.LowBatch
