/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutNormal

namespace FlatnessBits.BallCut
open FlatnessSupport Columns
open scoped Matrix
variable {m n : ℕ}
open Binary BitRoutine FieldOps FieldOffset
open AxisProduct (packet rowCount rowDim innerDim columns skip)
open GraphJoin (concat together erase)
open DescentPacket (wrap framed)
open VertexQuotient (literal constantQ)
open GaugeProduct (times)
open AxisVisit (each each_spec)
open TrialTransport (plus added)

attribute [local irreducible] AxisProduct.entry AxisProduct.slack AxisFold.dot
  TrialBits.le TrialBits.sqr GaugeProduct.product TrialTransport.plus
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def radius := SharpChoice.choose (TrialBits.le AxisProduct.slack (literal 0))
  (literal 1) AxisProduct.slack
def square := AxisFold.dot rowDim AxisProduct.entry AxisProduct.entry
def weight := plus square (TrialBits.sqr radius)
def intercept := GaugeProduct.product weight AxisProduct.rhs
def multiple := GaugeProduct.product (literal 2) radius

local notation "T" => packet A b D a

theorem radius_ok (i : Fin m) :
    radius.Emits (natural i.val ++ T) (rational (pivot (gap A b a i))) := by
  have hs := AxisProduct.margin A b D a i
  have he := SharpChoice.taken (TrialBits.compare hs (constantQ 0 _)) (constantQ 1 _) hs
  simpa only [radius,pivot,gap,decide_eq_true_eq,apply_ite rational] using he

theorem square_ok (i : Fin m) :
    square.Emits (natural i.val ++ T) (rational (row A D i ⬝ᵥ row A D i)) :=
  AxisFold.evaluated (columns A b D a i) _ _
    (AxisProduct.product A b D a i) (AxisProduct.product A b D a i)

theorem weight_ok (i : Fin m) :
    weight.Emits (natural i.val ++ T) (rational (factor A b D a i)) :=
  added (square_ok A b D a i) (TrialBits.squared (radius_ok A b D a i))

theorem multiple_ok (i : Fin m) :
    multiple.Emits (natural i.val ++ T) (rational (2 * pivot (gap A b a i))) :=
  times (constantQ 2 _) (radius_ok A b D a i)

theorem intercept_ok (i : Fin m) :
    intercept.Emits (natural i.val ++ T) (rational (plane A b D a i).2.2) :=
  times (weight_ok A b D a i) (chain (carry _ (peeked _ _)) (SystemOffsets.rhs A b i))

end FlatnessBits.BallCut
