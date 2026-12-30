/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardSeed

namespace FlatnessBits.Forward
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

variable (D : Shape n) (x : Fin n → ℚ) (X : Shape n) (r : Fin n)
local notation "Q" => packet D x X x
local notation "W" => natural (Fin.val r) ++ Q

open RowDigit (combine)
open FieldBranch (branch tagged selected)
attribute [local irreducible] write
def address := together (peek.seq InputAxis.binary) FieldOps.drop
def kernel := combine (FieldOps.drop.seq peek) (address.seq write)
def forward := combine (FieldBranch.tag true peek) kernel

def finish := FieldOps.drop.seq (FieldOps.drop.seq FieldOps.drop)
def moreRows := combine Driver.dec (FieldOps.drop.seq forward)
def body := Driver.guard.seq (branch (FieldBranch.tag false finish) (FieldBranch.tag true moreRows))

local notation "U" => frame (marks (Fin.val r)) ++ Q

theorem address_ok : address.Emits U W :=
  concat (chain (peeked _ _) (InputAxis.encoded _)) (dropped _ _)

theorem kernel_ok : kernel.Emits U (packet D x (advance D X r) x) :=
  concat (chain (chain (dropped _ _) (peeked _ _)) (framed _))
    (chain (address_ok D x X r) (write_ok D x X r))

theorem forward_ok :
    forward.Emits U (frame (marks (r.val + 1)) ++ packet D x (advance D X r) x) := by
  rw [QueueCount.succ]
  exact concat (chain (tagged true (peeked _ _)) (framed _)) (kernel_ok D x X r)

theorem dec_ok (j : ℕ) (s : Bits) :
    Driver.dec.Emits (frame (marks (j+1)) ++ s) (marks j) := by
  apply chain (peeked (marks (j+1)) _)
  rw [QueueCount.succ]
  exact selected _ _ true (copy_spec _)

theorem guarded (j k : ℕ) : Driver.guard.Emits (tape j k D x X)
    ((!(marks j).isEmpty) :: tape j k D x X) :=
  concat (chain (peeked _ _) (PortBatch.tested _)) (copy_spec _)

theorem step (j : ℕ) : body.Emits (tape (j+1) r.val D x X)
    (true :: tape j (r.val+1) D x (advance D X r)) := by
  have ht := guarded D x X (j+1) r.val
  rw [show (!(marks (j+1)).isEmpty) = true by simp [marks]] at ht
  refine chain ht (selected _ _ true (tagged true ?_))
  exact concat (chain (dec_ok j _) (framed _)) (chain (dropped _ _) (forward_ok D x X r))

theorem done (k : ℕ) : body.Emits (tape 0 k D x X) (false :: system X x) :=
  chain (guarded D x X 0 k) (selected _ _ false
    (tagged false (chain (dropped _ _) (chain (dropped _ _) (dropped _ _)))))

end FlatnessBits.Forward
