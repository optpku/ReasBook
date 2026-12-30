/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentSums
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpChoice
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialTransport

namespace FlatnessBits.MomentCode
open Binary BitRoutine FieldOps FieldOffset Columns AxisFold
open VertexQuotient (literal constantQ)
open TrialTransport (plus added)
open AxisProduct (skip)
open scoped Matrix
attribute [local irreducible] AxisFold.total firstCode secondCode width GaugeProduct.difference
  TrialBits.le SharpChoice.choose TrialTransport.plus AxisInverse.expected
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ)

def magnitude (f : BitRoutine) :=
  SharpChoice.choose (TrialBits.le (literal 0) f) f (GaugeProduct.difference (literal 0) f)

theorem abs_ok {f : BitRoutine} {s : Bits} {q : ℚ} (h : f.Emits s (rational q)) :
    (magnitude f).Emits s (rational |q|) := by
  have e := SharpChoice.taken (TrialBits.compare (constantQ 0 _) h) h
    (GaugeProduct.minus (constantQ 0 _) h)
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq]
    rwa [if_pos (decide_eq_true hq)] at e
  · rw [abs_of_neg (not_le.mp hq)]
    rwa [if_neg (by simp [hq]),zero_sub] at e

def perRow := total (drop.seq width)
  (magnitude (GaugeProduct.difference AxisInverse.expected secondCode))
def defect := plus (total width (magnitude firstCode)) (total width perRow)
def radiusCode := plus (total width (literal 1)) (literal 1)

local notation "T" => tape A b M D a w

theorem perRow_ok (j : Fin n) : perRow.Emits (natural j.val ++ T)
    (rational (∑ k, |(1 : Shape n) j k - Moment.second (A * D) w j k|)) :=
  summed (chain (skip _ _) (width_ok A b M D a w)) _ (fun k =>
    abs_ok (GaugeProduct.minus (AxisInverse.expected_ok T j k) (second_ok A b M D a w j k)))

theorem defect_ok : defect.Emits T (rational (Moment.residue (A * D) (b - A *ᵥ a) w)) :=
  added (summed (width_ok A b M D a w) (fun j => |Moment.first (A * D) (b - A *ᵥ a) w j|)
    (fun j => abs_ok (first_ok A b M D a w j)))
    (summed (width_ok A b M D a w) _ (perRow_ok A b M D a w))

theorem radius_ok : radiusCode.Emits T (rational (n + 1 : ℚ)) := by
  have h := summed (width_ok A b M D a w) (fun _ => 1) (fun _ => constantQ 1 _)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact added h (constantQ 1 _)

end FlatnessBits.MomentCode
