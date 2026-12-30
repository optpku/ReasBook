/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallObjectivePlane

namespace FlatnessBits.BallObjective
open Columns FlatnessSupport BallGain BallCut
open scoped Matrix
variable {m n : ℕ}
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open DescentPacket (wrap framed)
open VertexQuotient (literal constantQ divide divided)
open AxisVisit (each each_spec)
open InputAxis (height rows)
open AxisProduct (skip packet)
open MatrixCommit (copyBits copy_spec)

attribute [local irreducible] cell TrialBits.le AxisFold.every VertexQuotient.divide
  GaugeProduct.difference SharpChoice.choose VertexConstraint.sign height

def diagCode := (together (peek.seq (wrap false)) copyBits).seq cell
def nonposCode := TrialBits.le diagCode (literal 0)
def posCode := (GaugeProduct.difference (literal 0) diagCode).seq VertexConstraint.sign
def allCode := AxisFold.every height posCode
def safeCode := SharpChoice.choose nonposCode (literal 1) diagCode
def edgeCode := SharpChoice.choose nonposCode (literal (-1)) (literal 0)
def slopeCode := SharpChoice.choose (drop.seq allCode) (divide (literal (-1)) safeCode) edgeCode

variable (D : Shape n) (a : Fin n → ℚ)
local notation "T" => system D a

theorem diagonal (i : Fin n) :
    diagCode.Emits (natural i.val ++ T) (rational (D i i)) := by
  have hh := chain (peeked i.val.bits T) (framed _)
  rw [← FramePair.natural_frame] at hh
  exact chain (concat hh (copy_spec _)) (SystemOffsets.matrix D a i i)

theorem nonpos (i : Fin n) :
    nonposCode.Emits (natural i.val ++ T) [decide (D i i ≤ 0)] :=
  TrialBits.compare (diagonal D a i) (constantQ 0 _)

theorem sign (i : Fin n) :
    posCode.Emits (natural i.val ++ T) [decide (0 < D i i)] := by
  simpa only [sub_neg,posCode] using
    chain (GaugeProduct.minus (constantQ 0 _) (diagonal D a i)) (VertexConstraint.negative _)

theorem all_ok : allCode.Emits T [decide (∀ i, 0 < D i i)] :=
  AxisFold.verified (rows D a) (fun i => 0 < D i i) (sign D a)

theorem safe (i : Fin n) :
    safeCode.Emits (natural i.val ++ T) (rational (pivot (D i i))) := by
  simpa only [safeCode,pivot,decide_eq_true_eq,apply_ite rational] using
    SharpChoice.taken (nonpos D a i) (constantQ 1 _) (diagonal D a i)

theorem slope_ok (i : Fin n) :
    slopeCode.Emits (natural i.val ++ T) (rational (slope D i)) := by
  have hp := chain (skip i.val _) (all_ok D a)
  have hv := divided (constantQ (-1) _) (safe D a i) (positive _).ne'
  have he := SharpChoice.taken (nonpos D a i) (constantQ (-1) _) (constantQ 0 _)
  simpa only [slopeCode,edgeCode,slope,decide_eq_true_eq,apply_ite rational] using
    SharpChoice.taken hp hv he

end FlatnessBits.BallObjective
