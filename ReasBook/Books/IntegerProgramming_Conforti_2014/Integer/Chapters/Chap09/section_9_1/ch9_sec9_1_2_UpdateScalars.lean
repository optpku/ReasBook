/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateProducts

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

attribute [local irreducible] totalDiv row square image UpdateRoot.routine

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
local notation "T" => data e S d
local notation "U" => (d ᵥ* Prod.fst S)

def speed := totalDiv (literal 1)
  (product (literal 64) (plus (AxisFold.total rowCount (literal 1)) (literal 1)))
def scale := plus (literal 1) (product (literal 4) (product speed speed))
def ratio := totalDiv (difference (literal 0) (totalDiv speed (literal 4))) square
def shift := totalDiv speed (square.seq UpdateRoot.routine)

theorem speed_ok : speed.Emits T (rational (rate (Fintype.card ι))) := by
  have h := AxisFold.summed (number e S d) (fun _ => 1) (fun _ => constantQ 1 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [← Fintype.card_congr e, Fintype.card_fin]
  exact quotient (constantQ 1 _) (times (constantQ 64 _) (added h (constantQ 1 _)))

theorem scale_ok : scale.Emits T (rational (1 + 4 * rate (Fintype.card ι) ^ 2)) := by
  rw [sq]
  exact added (constantQ 1 _) (times (constantQ 4 _) (times (speed_ok e S d) (speed_ok e S d)))

theorem ratio_ok : ratio.Emits T (rational (-(rate (Fintype.card ι) / 4) / (U ⬝ᵥ U))) := by
  rw [← zero_sub]
  exact quotient (minus (constantQ 0 _) (quotient (speed_ok e S d) (constantQ 4 _))) (square_ok e S d)

theorem shift_ok :
    shift.Emits T (rational (rate (Fintype.card ι) / ceilingRoot (U ⬝ᵥ U))) :=
  quotient (speed_ok e S d) (chain (square_ok e S d)
    (UpdateRoot.ceiling_ok _ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))

end FlatnessBits.UpdateCode
