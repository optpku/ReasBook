/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutWrite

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

attribute [local irreducible] AxisInner.testRow AxisVisit.each planeCode SharpChoice.choose

def onRow := SharpChoice.choose AxisInner.testRow erase (planeCode.seq (wrap false))
def collect := each rowCount onRow
def routine := (together collect (erase.seq (wrap false))).seq peek

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Shape n) (a : Fin n → ℚ)

def bad := (List.finRange m).filter fun i => !decide (AxisInner.safe A b D a i)
def result := (bad A b D a).head?.map (plane A b D a)
def write (v : Option (Plane n)) := (v.map encode).getD []

local notation "T" => packet A b D a
local notation "P" => plane A b D a

theorem row_ok (i : Fin m) :
    onRow.Emits (natural i.val ++ T)
      (if AxisInner.safe A b D a i then [] else frame (encode (P i))) := by
  have he : erase.Emits (natural i.val ++ T) [] := ⟨1,rfl⟩
  simpa only [onRow,decide_eq_true_eq] using SharpChoice.taken (AxisInner.tested A b D a i)
    he (chain (plane_ok A b D a i) (framed _))

theorem collected : collect.Emits T ((bad A b D a).flatMap (frame ∘ encode ∘ P)) := by
  have h := each_spec (AxisProduct.rows A b D a)
    (fun i => if AxisInner.safe A b D a i then [] else frame (encode (P i)))
    (row_ok A b D a)
  have e (xs : List (Fin m)) :
      xs.flatMap (fun i => if AxisInner.safe A b D a i then [] else frame (encode (P i))) =
      (xs.filter (fun i => !decide (AxisInner.safe A b D a i))).flatMap (frame ∘ encode ∘ P) := by
    induction xs with
    | nil => rfl
    | cons i l ih =>
      by_cases hi : AxisInner.safe A b D a i <;> simp [hi,ih]
  rw [e] at h
  exact h

theorem emitted : routine.Emits T (write (result A b D a)) := by
  have he : erase.Emits T [] := ⟨1,rfl⟩
  refine chain (concat (collected A b D a) (chain he (framed []))) ?_
  unfold write result
  cases bad A b D a with
  | nil => exact peeked [] []
  | cons i l =>
    rw [List.flatMap_cons,List.append_assoc]
    exact peeked _ _

theorem all_safe : result A b D a = none ↔ ∀ i, AxisInner.safe A b D a i := by
  simp [result,bad]

theorem selected {p : Plane n} (h : result A b D a = some p) :
    ∃ i, ¬ AxisInner.safe A b D a i ∧ p = P i := by
  unfold result at h
  cases e : bad A b D a with
  | nil => simp [e] at h
  | cons i l =>
    have hm : i ∈ bad A b D a := by rw [e]; simp
    refine ⟨i,by simpa [bad] using hm,?_⟩
    simpa [e] using h.symm

end FlatnessBits.BallCut
