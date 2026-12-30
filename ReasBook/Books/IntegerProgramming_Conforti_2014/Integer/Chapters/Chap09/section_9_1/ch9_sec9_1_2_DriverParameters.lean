/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverUnary

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open FlatnessSupport
open UpdateSize (depth digits)
attribute [local irreducible] systemSize dimensionCode times plus lit

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

local notation "X₀" => system A b
local notation "L₀" => rational_linear_system_encoding_size A b

def determinantCode := plus (times (plus InputAxis.breadth
  (plus (times systemSize dimensionCode) systemSize)) InputAxis.breadth) (lit 1)
def ceilingCode := times InputAxis.breadth (plus (times (lit 2) determinantCode) (lit 1))
def lengthParam := plus (plus (times (lit 32)
  (plus (plus (lit 1) (plus InputAxis.breadth systemSize)) ceilingCode))
  (times InputAxis.height InputAxis.breadth)) (lit 2)

theorem determinant_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    determinantCode.Emits X₀ (marks (detBits n L₀)) := by
  have hw := columns_ok A b hc
  have hs := system_size_ok A b
  exact add_ok (times_ok (add_ok hw (add_ok (times_ok hs (dim_ok A b hc)) hs)) hw) (lit_ok 1 _)

theorem ceiling_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ceilingCode.Emits X₀ (marks (ceilingBits n L₀)) :=
  times_ok (columns_ok A b hc)
    (add_ok (times_ok (lit_ok 2 _) (determinant_ok A b hc)) (lit_ok 1 _))

theorem lengthParam_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    lengthParam.Emits X₀ (marks (inputBits A b)) := by
  have hw := columns_ok A b hc
  have hs := add_ok (add_ok (lit_ok 1 _) (add_ok hw (system_size_ok A b))) (ceiling_ok A b hc)
  exact add_ok (add_ok (times_ok (lit_ok 32 _) hs) (times_ok (InputAxis.rows A b) hw)) (lit_ok 2 _)

end FlatnessBits.Driver
