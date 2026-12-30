/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardWrite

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

open RowDigit (combine)
def tape (j k : ℕ) (D : Shape n) (x : Fin n → ℚ) (X : Shape n) :=
  frame (marks j) ++ (frame (marks k) ++ packet D x X x)

def header := InputAxis.height.seq InputAxis.binary
def zeros := each (FieldOps.drop.seq InputAxis.height) (literal 0)
def blank := together (together (together header header) (each InputAxis.height zeros))
  (each InputAxis.height offset)
def prepare := combine InputAxis.height (combine (Driver.lit 0) (combine copyBits blank))

variable (D : Shape n) (x : Fin n → ℚ)

theorem zeros_ok (i : Fin n) :
    zeros.Emits (natural i.val ++ system D x) (rationals ((0 : Shape n) i)) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (chain (skip _ _) (InputAxis.rows D x)) _ (fun _ => constantQ 0 _)

theorem blank_ok : blank.Emits (system D x) (system (0 : Shape n) x) := by
  have hn := InputAxis.rows D x
  have hh := chain hn (InputAxis.encoded n)
  have hv : (each InputAxis.height offset).Emits (system D x) (rationals x) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec hn _ (SystemOffsets.rhs D x)
  conv => rhs; rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hn _ (zeros_ok D x))) hv

theorem prepare_ok : prepare.Emits (system D x) (tape n 0 D x 0) :=
  concat (chain (InputAxis.rows D x) (framed _))
    (concat (chain (Driver.lit_ok 0 _) (framed _))
      (concat (chain (copy_spec _) (framed _)) (blank_ok D x)))

end FlatnessBits.Forward
