/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateScalars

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

attribute [local irreducible] scale ratio shift image row AxisProduct.left

variable {ι : Type} [Fintype ι] {k : ℕ}
variable (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
local notation "T" => data e S d
local notation "U" => (d ᵥ* Prod.fst S)

variable [DecidableEq ι]

def centerCode := difference AxisProduct.rhs (product (FieldOps.drop.seq shift) image)
def both (f : BitRoutine) := FieldOps.drop.seq (FieldOps.drop.seq f)
def entry := product (both scale) (plus AxisProduct.left (product (both ratio)
  (product (FieldOps.drop.seq image) (FieldOps.drop.tail.seq row))))

theorem center_ok (i : Fin k) :
    centerCode.Emits (natural i.val ++ T) (rational ((Central.advance S d).2 (e i))) := by
  simp only [Central.advance, Central.move, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact minus (chain (carry _ (peeked _ _)) (SystemOffsets.rhs (mat e S) (S.2 ∘ e) i))
    (times (chain (skip _ _) (shift_ok e S d)) (image_ok e S d i))

theorem entry_ok (i j : Fin k) :
    entry.Emits (query j.val i.val T) (rational ((Central.advance S d).1 (e i) (e j))) := by
  simp only [Central.advance, Central.update, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_vecMulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact times (chain (skip _ _) (chain (skip _ _) (scale_ok e S d)))
    (added (AxisProduct.coefficient (mat e S) (S.2 ∘ e) (mat e S) (d ∘ e) i j)
      (times (chain (skip _ _) (chain (skip _ _) (ratio_ok e S d)))
        (times (chain (skip _ _) (image_ok e S d i)) (chain (carry _ (skip _ _)) (row_ok e S d j)))))

end FlatnessBits.UpdateCode
