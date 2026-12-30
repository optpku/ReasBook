/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverCounters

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

attribute [local irreducible] radiusCode AxisInverse.sameIndex BoxProgram.power

def magnitude := radiusCode.seq BoxProgram.power
def seedCell := SharpChoice.choose AxisInverse.sameIndex
  (FieldOps.drop.seq (FieldOps.drop.seq magnitude)) (literal 0)
def seedLine := each (FieldOps.drop.seq dimensionCode) seedCell
def sizeCode := dimensionCode.seq InputAxis.binary
def initialCode := together (together (together sizeCode sizeCode) (each dimensionCode seedLine))
  (each dimensionCode (literal 0))

theorem magnitude_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    magnitude.Emits X₀ (rational ((2 : ℚ) ^ radiusBits n (inputBits A b))) := by
  have h := chain (radius_ok A b hc) (BoxProgram.power_spec _)
  simpa [magnitude] using h

local notation "M₀" => UpdateCode.mat (numbering n) (seed A b)

theorem seedCell_ok (hc : IsCompact (rational_matrix_polyhedron A b)) (i j : Fin (dim n)) :
    seedCell.Emits (query j.val i.val X₀) (rational (M₀ i j)) := by
  have h := SharpChoice.taken (AxisInverse.compare X₀ i j)
    (chain (skip _ _) (chain (skip _ _) (magnitude_ok A b hc))) (constantQ 0 _)
  by_cases hij : i = j <;> simpa [seedCell, seed, Central.initial, UpdateCode.mat,
    Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, hij] using h

theorem seedLine_ok (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin (dim n)) :
    seedLine.Emits (natural i.val ++ X₀) (rationals (M₀ i)) := by
  rw [rationals, List.ofFn_eq_map, List.flatMap_map]
  exact each_spec (chain (skip _ _) (dim_ok A b hc)) _ (seedCell_ok A b hc i)

theorem initial_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    initialCode.Emits X₀ (base (seed A b)) := by
  have hk := dim_ok A b hc
  have hh := chain hk (InputAxis.encoded _)
  have hv : (each dimensionCode (literal 0)).Emits X₀
      (rationals ((seed A b).2 ∘ numbering n)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec hk _ (fun _ => constantQ 0 _)
  unfold base UpdateCode.encode
  conv => rhs; rw [system, List.ofFn_eq_map, List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hk _ (seedLine_ok A b hc))) hv

end FlatnessBits.Driver
