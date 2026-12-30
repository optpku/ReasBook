/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisPoint

/-! Squared length of the displacement for the point branch in Remark 9.9. -/
namespace FlatnessBits.AxisEnergy
open Binary BitRoutine FieldOffset Columns AxisPair AxisFold AxisPoint
open scoped Matrix
attribute [local irreducible] AxisPair.coeff AxisPoint.point GaugeProduct.difference
  AxisFold.dot AxisFold.total TrialBits.le TrialBits.sqr
variable {n : ℕ} (U V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def delta := GaugeProduct.difference (GaugeCheck.cast point) center
def distance := dot rowDim coeff (withoutRow delta)
def energy := total dim (TrialBits.sqr distance)
def test := TrialBits.le energy (VertexQuotient.literal 1)

theorem displacement (j : Fin n) :
    delta.Emits (natural j.val ++ input U V M a)
      (rational ((RoundPoint.point a U V j : ℚ) - a j)) :=
  GaugeProduct.minus (GaugeCheck.as_rat (coordinate U V M a j)) (center_ok U V M a j)

theorem row (i : Fin n) :
    distance.Emits (natural i.val ++ input U V M a)
      (rational (PointTest.row M a (RoundPoint.point a U V) i)) :=
  evaluated (count U V M a i) (M i) (fun j => (RoundPoint.point a U V j : ℚ) - a j)
    (coeff_ok U V M a i) (fun j => ignore_row _ _ (displacement U V M a j))

theorem squared : energy.Emits (input U V M a)
    (rational (PointTest.energy M a (RoundPoint.point a U V))) :=
  summed (dim_ok U V M a) (fun i => (PointTest.row M a (RoundPoint.point a U V) i) ^ 2)
    (fun i => TrialBits.squared (row U V M a i))

theorem tested : test.Emits (input U V M a) [PointTest.check M a (RoundPoint.point a U V)] :=
  TrialBits.compare (squared U V M a) (VertexQuotient.constantQ _ _)

end FlatnessBits.AxisEnergy
