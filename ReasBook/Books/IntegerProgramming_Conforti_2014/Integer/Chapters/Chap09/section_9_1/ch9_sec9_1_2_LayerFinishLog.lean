/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerBatches

namespace FlatnessBits.LayerFinishLog
open BranchTape LiftPath LayerForest LayerExit LayerTrace LayerTrail
variable {k : ℕ} {rs : Queue k} {bs : Bits} {v : ℕ}

inductive Exit (k : ℕ) where
  | empty
  | hit (read : ℕ) (xs ys : Bits) (w : ℕ) (part : Part k)

def Exit.time (bs : Bits) : Exit k → ℕ
  | .empty => 4
  | .hit rd xs ys w p => rd + elapsed xs ys w p + 4 * bs.length + 13

def Exit.volume : Exit k → ℕ
  | .empty => 0
  | .hit _ xs ys _ p => xs.length + ys.length + p.volume

inductive Last : Queue k → Bits → Exit k → Prop
  | empty : Last [] [true] .empty
  | hit {r : Residual k} {rs : Queue k} {bs xs ys : Bits} {w : ℕ} {p : Part k}
      (ha : Account r rs bs xs ys w p) :
      Last (r :: rs) bs (.hit (FrameCursor.cost r) xs ys w p)

theorem unique {a b : Exit k} (h : Last rs bs a) (g : Last rs bs b) : a = b := by
  cases h with
  | empty => cases g; rfl
  | hit ha =>
    cases g with
    | hit hb =>
      obtain ⟨rfl, rfl, rfl, _, rfl⟩ := LayerExitUnique.unique ha hb
      rfl

theorem last (h : Stop rs bs v) (hs : Separate rs) :
    ∃! a, Last rs bs a ∧ v = Exit.time bs a := by
  cases h with
  | empty => exact ⟨_, ⟨.empty, rfl⟩, fun _ g ↦ unique g.1 .empty⟩
  | found hl hv =>
    obtain ⟨_, _, _, _, ha, rfl⟩ := LayerExit.found _ _ hl hs hv
    exact ⟨_, ⟨.hit ha, rfl⟩, fun _ g ↦ unique g.1 (.hit ha)⟩

theorem space {a : Exit k} (h : Last rs bs a) : 2 * a.volume + 4 ≤ a.time bs := by
  cases h with
  | empty => exact le_rfl
  | hit ha =>
    have hp := LayerExit.space ha.2.2
    simp only [Exit.volume, Exit.time, elapsed]
    omega

end FlatnessBits.LayerFinishLog
