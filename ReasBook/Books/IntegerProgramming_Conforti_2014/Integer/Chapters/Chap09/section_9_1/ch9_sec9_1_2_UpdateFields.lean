/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateCeiling

namespace FlatnessBits.UpdateCode
open scoped Matrix
open Binary BitRoutine FieldOps FieldOffset AxisFold
open GraphJoin (concat together)
open AxisProduct (packet rowCount rowDim skip rows columns)
open VertexQuotient (literal constantQ divide divided)
open GaugeProduct (product times minus difference)
open TrialTransport (plus added)
open Central (State rate ceilingRoot)
open QueueCount (marks)
attribute [local irreducible] AxisFold.dot AxisFold.total GaugeProduct.product GaugeProduct.difference
  VertexQuotient.divide TrialTransport.plus SharpChoice.choose

/-- Division with the same zero-denominator convention as the rational field. -/
def totalDiv (a b : BitRoutine) :=
  let ok := b.seq VertexQuotient.nonzero
  SharpChoice.choose ok (divide a (SharpChoice.choose ok b (literal 1))) (literal 0)

theorem quotient {a b : BitRoutine} {s : Bits} {x y : ℚ}
    (ha : a.Emits s (rational x)) (hb : b.Emits s (rational y)) :
    (totalDiv a b).Emits s (rational (x / y)) := by
  have h := chain hb (VertexQuotient.checked y)
  have hz := SharpChoice.taken h hb (constantQ 1 _)
  by_cases hy : y = 0
  · subst y
    simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at hz h
    simpa only [totalDiv,Bool.false_eq_true,if_false,div_zero] using
      SharpChoice.taken h (divided ha hz (by norm_num)) (constantQ 0 _)
  · rw [decide_eq_true hy] at h hz
    rw [if_pos rfl] at hz
    exact SharpChoice.taken h (divided ha hz hy) (constantQ 0 _)

variable {ι : Type} {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)

def mat := S.1.submatrix e e
def data := packet (mat e S) (S.2 ∘ e) (mat e S) (d ∘ e)
local notation "T" => data e S d

theorem number : rowCount.Emits T (marks k) := rows _ _ _ _
theorem inner (j : Fin k) : rowDim.Emits (natural j.val ++ T) (marks k) := columns _ _ _ _ j

def column := (RowDigit.combine (FieldOps.drop.seq peek)
  (FieldOps.drop.seq FieldOps.drop).tail).seq cell

theorem col_ok (j i : Fin k) :
    column.Emits (query i.val j.val T) (rational (S.1 (e i) (e j))) := by
  have hj : (FieldOps.drop.seq peek).Emits (query i.val j.val T) j.val.bits := by
    refine chain (skip _ _) ?_
    rw [FramePair.natural_frame]
    exact peeked _ _
  have ht := chain hj (DescentPacket.framed _)
  rw [← FramePair.natural_frame] at ht
  exact chain (concat ht (carry _ (chain (skip _ _) (dropped _ _))))
    (SystemOffsets.matrix (mat e S) (d ∘ e) i j)

end FlatnessBits.UpdateCode
