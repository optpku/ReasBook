/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutScalar

/-! The input holds two ordinary systems. All row indices and column
indices, as well as both dimensions in the result, are produced by code. -/
namespace FlatnessBits.BallCut
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ}
open Binary BitRoutine FieldOps FieldOffset
open AxisProduct (packet rowCount rowDim innerDim columns skip)
open GraphJoin (concat together erase)
open DescentPacket (wrap framed)
open VertexQuotient (literal constantQ)
open GaugeProduct (times)
open AxisVisit (each each_spec)
open TrialTransport (plus added)

attribute [local irreducible] AxisProduct.entry AxisProduct.slack AxisProduct.left
  AxisVisit.each GaugeProduct.product weight multiple intercept InputAxis.binary

def encode (p : Plane n) := frame (system p.1 p.2.1) ++ rational p.2.2
def cellCode := GaugeProduct.product (drop.seq AxisProduct.left)
  (GaugeProduct.product (drop.seq (drop.seq multiple)) (drop.tail.seq AxisProduct.entry))
def centerCode := GaugeProduct.product (drop.seq weight) AxisProduct.left
def lineCode := each innerDim cellCode
def matrixCode := each rowDim lineCode
def vectorCode := each rowDim centerCode
def widthCode := rowDim.seq InputAxis.binary
def systemCode := together (together (together widthCode widthCode) matrixCode) vectorCode
def planeCode := together (systemCode.seq (wrap false)) intercept

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

local notation "T" => packet A b D a
local notation "P" => plane A b D a

theorem cell_ok (i : Fin m) (j k : Fin n) :
    cellCode.Emits (natural k.val ++ query j.val i.val T) (rational ((P i).1 j k)) :=
  times (chain (skip _ _) (AxisProduct.coefficient A b D a i j))
    (times (chain (skip _ _) (chain (skip _ _) (multiple_ok A b D a i)))
      (chain (carry _ (skip _ _)) (AxisProduct.product A b D a i k)))

theorem center_ok (i : Fin m) (j : Fin n) :
    centerCode.Emits (query j.val i.val T) (rational ((P i).2.1 j)) :=
  times (chain (skip _ _) (weight_ok A b D a i)) (AxisProduct.coefficient A b D a i j)

theorem line_ok (i : Fin m) (j : Fin n) :
    lineCode.Emits (query j.val i.val T) (rationals ((P i).1 j)) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (chain (skip _ _) (columns A b D a i)) _ (cell_ok A b D a i j)

theorem system_ok (i : Fin m) :
    systemCode.Emits (natural i.val ++ T) (system (P i).1 (P i).2.1) := by
  have hn := columns A b D a i
  have hd := chain hn (InputAxis.encoded n)
  have hv : vectorCode.Emits (natural i.val ++ T) (rationals (P i).2.1) := by
    rw [rationals,List.ofFn_eq_map,List.flatMap_map]
    exact each_spec hn _ (center_ok A b D a i)
  rw [system,List.ofFn_eq_map,List.flatMap_map]
  exact concat (concat (concat hd hd) (each_spec hn _ (line_ok A b D a i))) hv

theorem plane_ok (i : Fin m) :
    planeCode.Emits (natural i.val ++ T) (encode (P i)) :=
  concat (chain (system_ok A b D a i) (framed _)) (intercept_ok A b D a i)

end FlatnessBits.BallCut
