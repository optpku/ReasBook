/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardImage

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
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

def width := FieldOps.drop.seq InputAxis.height
def asSystem := square width (GaugeCheck.cast AxisPair.fetch) AxisState.center

def write (h f : BitRoutine) := table h (table (FieldOps.drop.seq h) f)

theorem write_ok {s : Bits} {h f : BitRoutine} (hn : h.Emits s (QueueCount.marks n))
    (U : ZMatrix n) (hf : ∀ i j : Fin n, f.Emits (query j.val i.val s) (integer (U i j))) :
    (write h f).Emits s (entries U) :=
  table_spec hn _ (fun i => table_spec (chain (skip _ _) hn) _ (hf i))

def numerators := write InputAxis.height (cell.seq RowArithmetic.num)

variable (V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)
local notation "S" => state V M a

theorem width_ok : width.Emits S (QueueCount.marks n) :=
  chain (dropped _ _) (InputAxis.rows M a)

theorem system_ok : asSystem.Emits S (system (cast V) a) :=
  square_ok (width_ok V M a) _ _
    (fun i j => GaugeCheck.as_rat (AxisPair.fetched V M a i j)) (AxisState.centered V M a)

theorem numerators_ok : numerators.Emits (system (cast V) a) (entries V) :=
  write_ok (InputAxis.rows (cast V) a) V
    (fun i j => SharpInverse.integral (SystemOffsets.matrix (cast V) a i j))

end FlatnessBits.IntegerTable
