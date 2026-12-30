/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassProbe

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}

open FieldOffset (query)
open Rows (omitHead omit_ok partialM)
variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x
variable (j k : Fin n)
local notation "W" => query (Fin.val k) (Fin.val j) S
local notation "D" => (change B.basisMatrix V)ᵀ

open VertexQuotient (literal constantQ)
attribute [local irreducible] orthTable coordinate testedVector AxisFold.dot
  GaugeProduct.product GaugeProduct.difference VertexConstraint.sign

def weight (q : Polynomial ℕ) (c : ℚ) (f : BitRoutine) :=
  GaugeProduct.product (literal c) (AxisFold.dot ((orthTable q).seq InputAxis.height) f f)

theorem weight_ok (hq : Rows.Fits q) (c : ℚ) {f : BitRoutine} {v : Fin n → ℚ}
    (hf : ∀ i : Fin n, f.Emits (natural i.val ++ W) (rational (v i))) :
    (weight q c f).Emits W (rational (c * (v ⬝ᵥ v))) :=
  GaugeProduct.times (constantQ c _) (AxisFold.evaluated
    (chain (table_ok B V x j k hq) (InputAxis.rows _ _)) v v hf hf)

def comparePair (q : Polynomial ℕ) :=
  (GaugeProduct.difference (weight q 4 (testedVector q))
    (weight q 3 (coordinate q here))).seq VertexConstraint.sign

theorem bad_ok (hq : Rows.Fits q) (i : Fin (n - 1)) :
    (comparePair q).Emits (query i.val (i.val + 1) S) [bad B V i] := by
  let u := right n i
  let v := left n i
  have hx := weight_ok B V x u v hq 4 (v := probe B V u v) (probe_ok B V x u v hq)
  have hy := weight_ok B V x u v hq 3 (v := orth B V v)
    (coordinate_ok B V x u v hq (r := v) (first_ok u v S))
  simpa only [comparePair,bad,sub_neg] using
    chain (GaugeProduct.minus hx hy) (VertexConstraint.negative _)

end FlatnessBits.IntegerTable.Passes
