/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverSum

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
def lit (k : ℕ) := BinaryClock.compile [k]
def times (a b : BitRoutine) := each a (FieldOps.drop.seq b)

theorem lit_ok (k : ℕ) (x : Bits) : (lit k).Emits x (marks k) := by
  have h := BinaryClock.generates [k] x
  simpa only [ClockDigits.value, mul_zero, zero_add, mul_one, add_zero] using h

theorem times_ok {s : Bits} {a b : BitRoutine} {x y : ℕ}
    (ha : a.Emits s (marks x)) (hb : b.Emits s (marks y)) :
    (times a b).Emits s (marks (x*y)) := by
  have h := sum_ok ha (fun _ => y) (fun _ => chain (skip _ _) hb)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

def dimensionCode := times InputAxis.breadth (plus InputAxis.breadth (lit 1))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem columns_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    InputAxis.breadth.Emits (system A b) (marks n) := by
  apply InputAxis.columns
  cases m with
  | succ m => exact Or.inl (by omega)
  | zero =>
    have h := DirectionCharge.dimension A b hc
    right
    simpa [rational_linear_system_encoding_size, rational_matrix_encoding_size,
      EncodingSize.rationalVector] using h

theorem dim_ok (hc : IsCompact (rational_matrix_polyhedron A b)) :
    dimensionCode.Emits (system A b) (marks (dim n)) :=
  times_ok (columns_ok A b hc) (add_ok (columns_ok A b hc) (lit_ok 1 _))

end FlatnessBits.Driver
