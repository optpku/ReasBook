/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallObjectiveRead

namespace FlatnessBits.BallObjective
open Columns FlatnessSupport BallGain BallCut
open scoped Matrix
variable {m n : ℕ}
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open DescentPacket (wrap framed)
open VertexQuotient (literal constantQ divide divided)
open AxisVisit (each each_spec)
open InputAxis (height rows)
open AxisProduct (skip packet)
open MatrixCommit (copyBits copy_spec)

attribute [local irreducible] slopeCode diagCode AxisInverse.sameIndex AxisVisit.each
  InputAxis.height InputAxis.binary AxisFold.dot SharpChoice.choose

def item := SharpChoice.choose AxisInverse.sameIndex (drop.seq slopeCode) (literal 0)
def line := each (drop.seq height) item
def body := each height line
def zeros := each height (literal 0)
def count := height.seq InputAxis.binary
def fields := together (together (together count count) body) zeros
def levelCode := AxisFold.dot height slopeCode diagCode
def program := together (fields.seq (wrap false)) levelCode

variable (D : Shape n) (a : Fin n → ℚ)
local notation "T" => system D a

theorem item_ok (i j : Fin n) :
    item.Emits (query j.val i.val T) (rational ((guide D).1 i j)) := by
  have h := SharpChoice.taken (AxisInverse.compare T i j)
    (chain (skip _ _) (slope_ok D a i)) (constantQ 0 _)
  by_cases e : i = j <;> simpa [item,guide,Matrix.diagonal_apply,e] using h

theorem line_ok (i : Fin n) :
    line.Emits (natural i.val ++ T) (rationals ((guide D).1 i)) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (chain (skip _ _) (rows D a)) _ (item_ok D a i)

theorem fields_ok : fields.Emits T (system (guide D).1 (guide D).2.1) := by
  have hv : zeros.Emits T (rationals (guide D).2.1) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec (rows D a) _ (fun i => constantQ 0 _)
  conv => rhs; rw [system,List.ofFn_eq_map,List.flatMap_map]
  have hh := chain (rows D a) (InputAxis.encoded n)
  exact concat (concat (concat hh hh) (each_spec (rows D a) _ (line_ok D a))) hv

theorem program_ok : program.Emits T (encode (guide D)) :=
  concat (chain (fields_ok D a) (framed _))
    (AxisFold.evaluated (rows D a) (slope D) (fun i => D i i) (slope_ok D a) (diagonal D a))

end FlatnessBits.BallObjective
