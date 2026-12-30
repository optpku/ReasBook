/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentRead

namespace FlatnessBits.MomentCode
open Binary BitRoutine FieldOps FieldOffset Columns QueueCount AxisFold
open GaugeProduct (product times)
open AxisProduct (skip)
open scoped Matrix
attribute [local irreducible] AxisFold.total normal gap weight count width GaugeProduct.product
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ)

def massCode := total count (product weight (TrialBits.sqr gap))
def ignoreOne (p : BitRoutine) := drop.tail.seq p
def left := ignoreOne normal
def right := drop.tail.tail.seq normal
def firstCode := total (drop.seq count) (product (ignoreOne (product weight gap)) normal)
def secondCode := total (drop.seq (drop.seq count))
  (product (product (ignoreOne (ignoreOne weight)) left) right)

local notation "T" => tape A b M D a w

theorem mass_ok : massCode.Emits T (rational (Moment.mass (b - A *ᵥ a) w)) :=
  summed (count_ok A b M D a w) _ (fun i =>
    times (weight_ok A b M D a w i) (TrialBits.squared (gap_ok A b M D a w i)))

theorem first_ok (j : Fin n) : firstCode.Emits (natural j.val ++ T)
    (rational (Moment.first (A * D) (b - A *ᵥ a) w j)) :=
  summed (chain (skip _ _) (count_ok A b M D a w)) _ (fun i =>
    times (chain (carry _ (skip _ _)) (times (weight_ok A b M D a w i)
      (gap_ok A b M D a w i))) (normal_ok A b M D a w i j))

theorem second_ok (j k : Fin n) : secondCode.Emits (query k.val j.val T)
    (rational (Moment.second (A * D) w j k)) := by
  refine summed (chain (skip _ _) (chain (skip _ _) (count_ok A b M D a w)))
    (fun i => w i * (A * D) i j * (A * D) i k) ?_
  intro i
  have hw := chain (carry i.val (skip k.val (natural j.val ++ T)))
    (chain (carry _ (skip _ _)) (weight_ok A b M D a w i))
  have hj := chain (carry i.val (skip k.val (natural j.val ++ T))) (normal_ok A b M D a w i j)
  have hk := chain (carry i.val (carry k.val (skip j.val T))) (normal_ok A b M D a w i k)
  exact times (times hw hj) hk

end FlatnessBits.MomentCode
