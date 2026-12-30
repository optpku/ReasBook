/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassColumn

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}


attribute [local irreducible] reduceOne control
variable {p q : Polynomial ℕ}

def duplicate := combine second (FieldOps.drop)
def outer (p q : Polynomial ℕ) := combine Driver.dec
  (combine (FieldBranch.tag true second) (duplicate.seq (reduceOne p q)))
def start := combine width (combine (Driver.lit 0) copyBits)

variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

theorem start_ok : start.Emits S (tape n 0 S) :=
  concat (chain (width_ok V B.basisMatrix x) (framed _))
    (concat (chain (Driver.lit_ok 0 _) (framed _)) (copy_spec _))

theorem duplicate_ok (j k : ℕ) (s : Bits) :
    duplicate.Emits (tape j k s) (tape k k s) :=
  concat (chain (second_ok j k s) (framed _)) (dropped _ _)

theorem next_index (j k : ℕ) (s : Bits) :
    (FieldBranch.tag true second).Emits (tape j k s) (marks (k+1)) := by
  rw [QueueCount.succ]
  exact tagged true (second_ok j k s)

def outerState (m : ℕ) := tape (n - m) m (state (sweep B V m) B.basisMatrix x)

theorem outer_step (hp : Enough p) (hq : Rows.Fits q) (hv : IsUnit V.det)
    (m : ℕ) (hm : m < n) :
    (control (outer p q)).Emits (outerState B V x m) (true :: outerState B V x (m + 1)) := by
  let j : Fin n := ⟨m,hm⟩
  obtain ⟨hu,_,hs⟩ := sweep_spec B V hv m hm.le
  have hr : SweepWidth.Ready B (sweep B V m) j := by
    intro i hi k hk
    rw [coeff_real B _ hu]
    exact hs i hi k hk
  have h := column_ok B _ x hp hq hu j hr
  have he : n - m = n - (m + 1) + 1 := by omega
  unfold outerState
  rw [he,sweep]
  rw [dif_pos hm]
  exact more (concat (chain (dec_ok _ _) (framed _))
    (concat (chain (next_index _ _ _) (framed _)) (chain (duplicate_ok _ _ _) h)))

end FlatnessBits.IntegerTable.Passes
