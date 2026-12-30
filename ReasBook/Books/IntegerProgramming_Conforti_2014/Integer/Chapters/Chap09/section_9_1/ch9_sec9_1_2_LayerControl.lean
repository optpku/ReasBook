/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSwitch

namespace FlatnessBits.LayerControl
open BranchTape LiftPath LayerCells Binary
open ResidualStorage (record)
variable {k : ℕ} {cell : BitRoutine} {f : ℕ}

/-- Fuel exhaustion on a busy queue cannot manufacture a successful output. -/
def reject : BitRoutine where
  code := []
  fuel := fun _ ↦ 0
  polynomial := ⟨0, by simp⟩

def rounds (k : ℕ) (cell : BitRoutine) : ℕ → BitRoutine
  | 0 => LayerGateCode.guard reject
  | f + 1 => LayerGateCode.guard ((BitRoutine.head true cell).seq
      (LayerSwitch.dispatch k (rounds k cell f)))

theorem empty (k : ℕ) (cell : BitRoutine) (f : ℕ) :
    (rounds k cell f).Emits [] [true] := by
  cases f <;> rw [rounds] <;> exact LayerGateCode.empty _

theorem advance {r : Residual k} {rs : Queue k} {raw bs : Bits}
    (hc : cell.Emits (record r) raw)
    (hd : (LayerSwitch.dispatch k (rounds k cell f)).Emits (frame raw ++ pack rs) bs) :
    (rounds k cell (f + 1)).Emits (pack (r :: rs)) bs := by
  rw [rounds]
  apply LayerGateCode.nonempty
  rw [LayerCells.cons]
  exact BitRoutine.chain (BitRoutine.first true (pack rs) hc) hd

def launch (k : ℕ) (cell : BitRoutine) :=
  LayerSwitch.beginQueue k (rounds k cell (LayerLimit.allowance k + 1))

end FlatnessBits.LayerControl
