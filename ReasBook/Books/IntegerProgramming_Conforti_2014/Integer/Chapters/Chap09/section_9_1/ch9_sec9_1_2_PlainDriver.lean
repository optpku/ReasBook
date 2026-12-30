/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainAssembly
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainProject

namespace FlatnessBits.PlainDriver
open SystemReader BranchTape Polynomial PlainTape
open QueueFields (Output)
open ChildBatch (assembled prefixWord)
variable {d k : ℕ}

/-- Charge the scan separately. The preparation and all parent copies need
only a linear term in the reference time. -/
def amp (k t : ℕ) := ReturnBound.amp k t + 32*t

theorem widen (k t : ℕ) : ReturnBound.amp k t ≤ amp k t := Nat.le_add_right _ _

theorem super (k t u : ℕ) : amp k t + amp k u ≤ amp k (t+u) := by
  have h := ReturnBound.super k t u
  unfold amp
  omega

theorem composition (k : ℕ) (f : Polynomial ℕ) :
    ∃ g : Polynomial ℕ, ∀ l, g.eval l = amp k (f.eval l) := by
  obtain ⟨g,hg⟩ := ReturnBound.composition k f
  exact ⟨g+32*f, fun l ↦ by simp only [eval_add, eval_mul, eval_ofNat, hg, amp]⟩

def process (k : ℕ) (p : Output) (rs : Queue d) :=
  ReturnBound.batch k (assemble p rs)

def start (rs : Queue k) := process k ([],0) rs

def children (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  process k (prefixWord k s xs h rs) rs

theorem timed (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1) (h : PackedLeaf.Valid k (assembled p.1 rs)) :
    ∃ y t c, FrameCursor.scan k (assembled p.1 rs) h = some (y,t) ∧
      let z := PackedLeaf.package (assembled p.1 rs) y
      QueueReturn.process k (assembled p.1 rs) = some (z,c) ∧
      process k p rs = some (z,(assemble p rs).2+c) ∧
      (QueueReturn.wire z).length < c ∧
      (assemble p rs).2 ≤ 32*(assembled p.1 rs).length+17 ∧
      c ≤ ReturnBound.rate k (assembled p.1 rs).length := by
  obtain ⟨y,t,c,he,hc,hl,hb⟩ := QueueReturn.timed _ h
  refine ⟨y,t,c,he,hc,?_,hl,(linear p rs hn ht).2.2,?_⟩
  · rw [process, ReturnBound.batch, assembled_ok, hc]
    rfl
  · unfold ReturnBound.rate
    omega

theorem compare (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1)
    (a : Output) (h : PackedLeaf.Valid k a.1) (ha : a.1 = assembled p.1 rs)
    (hl : a.1.length < a.2) :
    ∃ y t c, (FrameCursor.scan k a.1 h).map (fun b ↦ (PackedLeaf.package a.1 b.1, a.2+b.2)) =
      some (y, t) ∧ process k p rs = some (y, c) ∧ c ≤ amp k t := by
  obtain ⟨xs, v⟩ := a
  dsimp only at ha hl
  subst xs
  obtain ⟨y,t,c,he,_,hc,_,hu,hb⟩ := timed p rs hn ht h
  refine ⟨_,v+t,_,?_,hc,?_⟩
  · dsimp only at he ⊢
    rw [he];rfl
  · have hh := hb.trans (ReturnBound.mono k
      (show (assembled p.1 rs).length ≤ v+t by omega))
    have hv := hh.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < v+t))
    unfold amp ReturnBound.amp
    omega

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
  frontier := some ⟨PlainProject.project, PlainProject.bound amp (fun _ _ ↦ Nat.le_add_left _ _)⟩
  writers := some ⟨start, children, start_cost, children_cost⟩

theorem starts (rs : Queue k) :
    @ReturnControl.seed compiled k rs = start rs := rfl

theorem expands (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    @ReturnControl.batch compiled k s xs h rs = children k s xs h rs := rfl

theorem projects (s : Input) (d : Fin s.n → ℤ) :
    @ReturnControl.expand compiled s d = PlainProject.project s d := rfl

end FlatnessBits.PlainDriver
