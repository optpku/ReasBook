/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardCell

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

attribute [local irreducible] pick
def size := FieldOps.drop.seq AxisProduct.rowCount
def line := each (FieldOps.drop.seq size) pick
def rhs := FieldOps.drop.tail.seq AxisProduct.rhs
def count := size.seq InputAxis.binary
def write := together (together (together count count) (each size line)) (each size rhs)

theorem size_ok : size.Emits W (marks n) :=
  chain (skip _ _) (AxisProduct.rows D x X x)

theorem line_ok (i : Fin n) :
    line.Emits (natural i.val ++ W) (rationals (advance D X r i)) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (chain (skip _ _) (size_ok D x X r)) _ (pick_ok D x X r i)

theorem rhs_ok (i : Fin n) :
    rhs.Emits (natural i.val ++ W) (rational (x i)) :=
  chain (carry i.val (skip r.val Q))
    (chain (carry i.val (peeked _ _)) (SystemOffsets.rhs D x i))

theorem write_ok : write.Emits W (system (advance D X r) x) := by
  have hn := size_ok D x X r
  have hh := chain hn (InputAxis.encoded n)
  have hv : (each size rhs).Emits W (rationals x) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec hn _ (rhs_ok D x X r)
  conv => rhs; rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hn _ (line_ok D x X r))) hv

end FlatnessBits.Forward
