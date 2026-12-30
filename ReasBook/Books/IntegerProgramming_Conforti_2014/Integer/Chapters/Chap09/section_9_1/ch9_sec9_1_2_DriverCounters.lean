/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverParameters
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverBounds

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

attribute [local irreducible] lengthParam

def depthCode := plus (lit 15) (times lengthParam (lit 11))
def radiusCode := plus dimensionCode (plus lengthParam (lit 2))
def placesCode := plus (plus (plus depthCode (lit 15)) (times (lit 3) dimensionCode))
  (plus (plus (times dimensionCode dimensionCode) dimensionCode) dimensionCode)
def clockCode := times (times (lit 512) (plus dimensionCode (lit 1)))
  (plus (times (plus (plus radiusCode dimensionCode) depthCode) dimensionCode) (lit 1))

theorem depth_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    depthCode.Emits X₀ (marks (depth A b)) :=
  add_ok (lit_ok 15 _) (times_ok (lengthParam_ok A b hc) (lit_ok 11 _))

theorem radius_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    radiusCode.Emits X₀ (marks (radiusBits n (inputBits A b))) :=
  add_ok (dim_ok A b hc) (add_ok (lengthParam_ok A b hc) (lit_ok 2 _))

theorem places_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    placesCode.Emits X₀ (marks (digits A b)) := by
  have hk := dim_ok A b hc
  exact add_ok (add_ok (add_ok (depth_ok A b hc) (lit_ok 15 _)) (times_ok (lit_ok 3 _) hk))
    (add_ok (add_ok (times_ok hk hk) hk) hk)

theorem clock_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    clockCode.Emits X₀ (marks (roundsNeeded A b)) := by
  have hk := dim_ok A b hc
  have hr := add_ok (add_ok (radius_ok A b hc) hk) (depth_ok A b hc)
  exact times_ok (times_ok (lit_ok 512 _) (add_ok hk (lit_ok 1 _)))
    (add_ok (times_ok hr hk) (lit_ok 1 _))

end FlatnessBits.Driver
