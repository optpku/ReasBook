/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassTape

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


attribute [local irreducible] Rows.applyShear

def doubleDrop := FieldOps.drop.seq FieldOps.drop
def second := FieldOps.drop.seq peek

theorem second_ok (r k : ℕ) (s : Bits) : second.Emits (tape r k s) (marks k) :=
  chain (dropped _ _) (peeked _ _)

theorem strip (r k : ℕ) (s : Bits) : doubleDrop.Emits (tape r k s) s :=
  chain (dropped _ _) (dropped _ _)

def control (f : BitRoutine) := Driver.guard.seq
  (branch (FieldBranch.tag false doubleDrop) (FieldBranch.tag true f))

theorem guard (r k : ℕ) (s : Bits) : Driver.guard.Emits (tape r k s)
    ((!(marks r).isEmpty) :: tape r k s) :=
  concat (chain (peeked _ _) (PortBatch.tested _)) (copy_spec _)

theorem stop (f : BitRoutine) (k : ℕ) (s : Bits) :
    (control f).Emits (tape 0 k s) (false :: s) :=
  chain (guard 0 k s) (selected _ _ false (tagged false (strip _ _ _)))

theorem more {f : BitRoutine} {r k : ℕ} {s y : Bits}
    (h : f.Emits (tape (r + 1) k s) y) :
    (control f).Emits (tape (r + 1) k s) (true :: y) := by
  have ht := guard (r + 1) k s
  rw [show (!(marks (r + 1)).isEmpty) = true by simp [marks]] at ht
  exact chain ht (selected _ _ true (tagged true h))

def indices := together (Driver.dec.seq InputAxis.binary)
  (together (second.seq InputAxis.binary) doubleDrop)

theorem indices_ok (r k : ℕ) (s : Bits) :
    indices.Emits (tape (r + 1) k s) (FieldOffset.query r k s) :=
  concat (chain (dec_ok _ _) (InputAxis.encoded _))
    (concat (chain (second_ok _ _ _) (InputAxis.encoded _)) (strip _ _ _))

def inner (q : Polynomial ℕ) :=
  combine Driver.dec (combine second (indices.seq (Rows.applyShear q)))

variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

theorem inner_step {q : Polynomial ℕ} (hq : Rows.Fits q) (j k : Fin n) :
    (control (inner q)).Emits (tape (k.val + 1) j.val S)
      (true :: tape k.val j.val (state (shear B V j k) B.basisMatrix x)) :=
  more (concat (chain (dec_ok _ _) (framed _))
    (concat (chain (second_ok _ _ _) (framed _))
      (chain (indices_ok _ _ _) (Rows.shear_ok B V x hq j k))))

end FlatnessBits.IntegerTable.Passes
