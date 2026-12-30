/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableWrite

namespace FlatnessBits.IntegerTable.Rows
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open Conforti96.RationalOrthogonal
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}

open RowDigit (combine)
open FieldBranch (branch tagged selected)
open Forward (tape address address_ok finish guarded dec_ok)
open QueueCount (marks)
open AxisProduct (packet)
open Polynomial AxisCost
variable (D : Shape n) (x : Fin n → ℚ) (r : Fin n)
local notation "T" => partialM D (Fin.val r)
local notation "W" => natural (Fin.val r) ++ AxisProduct.packet D x T x

attribute [local irreducible] writeRow Forward.address

def replaceTable := combine (FieldOps.drop.seq peek) (Forward.address.seq writeRow)
def progress := combine (FieldBranch.tag true peek) replaceTable
def nextState := combine Driver.dec (FieldOps.drop.seq progress)
def tick := Driver.guard.seq (branch (FieldBranch.tag false finish) (FieldBranch.tag true nextState))

local notation "U" => frame (marks (Fin.val r)) ++ packet D x T x

theorem progress_ok :
    progress.Emits U (frame (marks (r.val + 1)) ++ packet D x (partialM D (r.val + 1)) x) := by
  rw [QueueCount.succ]
  exact concat (chain (tagged true (peeked _ _)) (framed _))
    (concat (chain (chain (dropped _ _) (peeked _ _)) (framed _))
      (chain (Forward.address_ok D x T r) (writeRow_ok D x r)))

theorem tick_ok (j : ℕ) : tick.Emits (tape (j+1) r.val D x T)
    (true :: tape j (r.val + 1) D x (partialM D (r.val + 1))) := by
  have ht := guarded D x T (j+1) r.val
  rw [show (!(marks (j+1)).isEmpty) = true by simp [marks]] at ht
  refine chain ht (selected _ _ true (tagged true ?_))
  exact concat (chain (dec_ok j _) (framed _)) (chain (dropped _ _) (progress_ok D x r))

theorem stop_ok (A : Shape n) (k : ℕ) : tick.Emits (tape 0 k D x A) (false :: system A x) :=
  chain (guarded D x A 0 k) (selected _ _ false
    (tagged false (chain (dropped _ _) (chain (dropped _ _) (dropped _ _)))))

end FlatnessBits.IntegerTable.Rows
