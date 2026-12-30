/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassBasis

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


open BasisConditions
open FieldOffset (query)
open VertexQuotient (literal constantQ)
open RowBounded (both and_bits)
attribute [local irreducible] AxisFold.every TrialBits.le Rows.coefficient SharpChoice.choose

def small (q : Polynomial ℕ) := RowBounded.both
  (TrialBits.le (literal (-(1/2 : ℚ))) (Rows.coefficient q))
  (TrialBits.le (Rows.coefficient q) (literal (1/2)))

def prior := (together secondIndex (together here rest)).seq Driver.testUpper
def checkEntry (q : Polynomial ℕ) := SharpChoice.choose prior (small q) (TrialBits.bit true)
def checkSize (q : Polynomial ℕ) :=
  AxisFold.every width (AxisFold.every (Rows.omitHead width) (checkEntry q))

variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

theorem prior_ok (j k : Fin n) (s : Bits) : prior.Emits (query k.val j.val s) [decide (k < j)] :=
  chain (concat (IntegerTable.second_ok j k s) (concat (first_ok j k s) (rest_ok j k s)))
    (Driver.upper_ok k j s)

def smallAt (j k : Fin n) := if k < j then
  decide (-(1/2 : ℚ) ≤ coeff B V j k) && decide (coeff B V j k ≤ 1/2) else true

theorem checkEntry_ok (hq : Rows.Fits q) (j k : Fin n) :
    (checkEntry q).Emits (query k.val j.val S) [smallAt B V j k] := by
  have h := Rows.coefficient_ok B V x hq j k
  have hc := SharpChoice.taken (prior_ok j k S)
    (and_bits (TrialBits.compare (constantQ (-(1/2 : ℚ)) _) h)
      (TrialBits.compare h (constantQ (1/2) _))) (TrialBits.value true _)
  by_cases hk : k < j <;> simpa [smallAt,checkEntry,small,hk] using hc

theorem all_bits {d : ℕ} {s : Bits} {g f : BitRoutine}
    (hg : g.Emits s (marks d)) (p : Fin d → Bool)
    (hf : ∀ i, f.Emits (natural i.val ++ s) [p i]) :
    (AxisFold.every g f).Emits s [(List.finRange d).all p] := by
  have he : (List.finRange d).all p = decide (∀ i, p i = true) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [he]
  exact AxisFold.verified hg (fun i => p i = true) (fun i => by simpa using hf i)

theorem checkSize_ok (hq : Rows.Fits q) : (checkSize q).Emits S [sizeOK B V] := by
  have hw := width_ok V B.basisMatrix x
  exact all_bits hw (fun j => (List.finRange n).all (smallAt B V j))
    (fun j => all_bits (Rows.omit_ok _ hw) (smallAt B V j) (checkEntry_ok B V x hq j))

end FlatnessBits.IntegerTable.Passes
