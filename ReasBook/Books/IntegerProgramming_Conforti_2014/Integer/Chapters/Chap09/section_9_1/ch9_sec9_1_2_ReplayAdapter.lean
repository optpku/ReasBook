/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnReplay

/-! A reusable return operation for the search. The interface uses the
previous replay as a specification. It never executes that reference
when producing the answer. -/
namespace FlatnessBits.ReplayAdapter

class Backend where
  apply : ∀ (k n : ℕ) (xs : Bits), ReplayPack.Valid k n xs → Bits × ℕ
  spec : ∀ {k n : ℕ} {xs : Bits} (h : ReplayPack.Valid k n xs),
    let a := apply k n xs h
    let b := ReplaySpace.replay k n xs h
    a.1 = b.1 ∧ a.2 ≤ (MarkerStart.budget n.factorial).eval b.2 + 2*b.2

abbrev columns : Backend := ⟨ColumnReplay.replay, ColumnReplay.relative⟩
abbrev reference : Backend := ⟨FramedReplay.replay, FramedReplay.relative⟩

variable [Backend] {k : ℕ}
open PackedLeaf (Valid)
open SharedMarkerSearch (scale basic amp)
def tagged (k : ℕ) (ys : Bits) (h : ReplayPack.Valid 0 k ys) :=
  let a := Backend.apply 0 k ys h
  let b := RoutineRun.attach [false] a.1
  (b.1, a.2+b.2)

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option Bits × ℕ :=
  let a := DirectLeaf.read k xs h
  match e : TagReader.tag a.1 with
  | none => by
    exfalso
    obtain ⟨_, _, _, he, _⟩ := DirectLeaf.lawful h
    have bad := he.symm.trans e
    cases bad
  | some (false, _, u) => (none, a.2+u)
  | some (true, ys, u) =>
    let w := tagged k ys (DirectLeaf.legal e)
    (some w.1, a.2+u+w.2)

theorem same {xs : Bits} (h : Valid k xs) :
    (scan k xs h).1 = (ReplaySpace.scan k xs h).1 := by
  simp only [scan, ReplaySpace.scan]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · simp only [tagged, ReplaySpace.tagged, (Backend.spec (DirectLeaf.legal he)).1]

def point (k : ℕ) (v : PathCursor.View) (bs : Bits) (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  let a := Backend.apply v.body.width k x.1 (PathSlice.legal h)
  let b := RoutineRun.attach [false] a.1
  (b.1, x.2+a.2+b.2)

theorem scan_bound {xs : Bits} (h : PackedLeaf.Valid k xs) {t : ℕ}
    (ht : (ReplaySpace.scan k xs h).2 ≤ 16 * t) : (ReplayAdapter.scan k xs h).2 ≤ amp k t := by
  simp only [ReplayAdapter.scan, ReplaySpace.scan] at ht ⊢
  split <;> rename_i he <;> split at ht <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · obtain ⟨_, _, _, hv, _⟩ := DirectLeaf.lawful h
    rw [he] at hv
    contradiction
  · exact ht.trans (basic _ _)
  · have g := DirectLeaf.legal he
    obtain ⟨hx, hc⟩ := Backend.spec g
    have hp := ReplaySpace.paid g
    rw [ReplaySpace.ticks] at hp
    simp only [ReplayAdapter.tagged, ReplaySpace.tagged, hx, ← Nat.add_assoc] at ht ⊢
    exact scale hc (by omega) ht

theorem point_cost (k : ℕ) (v : PathCursor.View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := ReplayAdapter.point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ amp k b.2 := by
  obtain ⟨hx, ht⟩ := ReplaySpace.point_cost k v bs h
  obtain ⟨he, hc⟩ := Backend.spec (PathSlice.legal h)
  have hp := ReplaySpace.paid (PathSlice.legal h)
  rw [ReplaySpace.ticks] at hp
  simp only [ReplayAdapter.point, ReplaySpace.point, he] at hx ht ⊢
  exact ⟨hx, scale hc (by omega) (ht.trans (by omega))⟩

end FlatnessBits.ReplayAdapter
