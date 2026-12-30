/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpColumn
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpPoint

namespace FlatnessBits.SharpAnswer
open Binary BitRoutine Columns VertexDeterminant SharpChoice SharpColumn
open FieldBranch (tag tagged)
attribute [local irreducible] TrialBits.le SimplexRows.dot GaugeProduct.difference
variable {n : ℕ} {s : Bits} (D : Table n) (u v : CutMatrix.Code n)
  (c z : Fin n → BitRoutine)

def distance (i : Fin n) := SimplexRows.dot (D i)
  (fun j => GaugeProduct.difference (GaugeCheck.cast (z j)) (c j))

def test := TrialBits.le (GaugeProduct.sum (fun i => TrialBits.sqr (distance D c z i)))
  (VertexQuotient.literal 1)

def fallback (point : BitRoutine) : List (Fin n) → BitRoutine
  | [] => point
  | i :: is => tag true (SharpChoice.fold (record D u v) i is).2

def routine :=
  let w := SharpPoint.point u v c
  let p := tag false (CutAffine.vec w)
  choose (test D c w) p (fallback D u v p (List.finRange n))

variable (C : Shape n) (U V : ZMatrix n) (a : Fin n → ℚ)

theorem tested (x : Fin n → ℤ) (hd : VertexDeterminant.Reads D s C)
    (hc : ∀ k, (c k).Emits s (rational (a k))) (hz : ∀ k, (z k).Emits s (integer (x k))) :
    (test D c z).Emits s [PointTest.check C a x] := by
  have hr (i : Fin n) : (distance D c z i).Emits s (rational (PointTest.row C a x i)) :=
    SimplexRows.evaluated _ _ (C i) (fun j => (x j : ℚ) - a j) (hd i)
      (fun j => GaugeProduct.minus (GaugeCheck.as_rat (hz j)) (hc j))
  exact TrialBits.compare (GaugeProduct.summed _ (fun i => (PointTest.row C a x i)^2)
    (fun i => TrialBits.squared (hr i))) (VertexQuotient.constantQ _ _)

theorem directed (hd : VertexDeterminant.Reads D s C) (hu : CutMatrix.Produces u s U)
    (hv : CutMatrix.Produces v s V) {p : BitRoutine} {w : Bits} (hp : p.Emits s w)
    (xs : List (Fin n)) :
    (fallback D u v p xs).Emits s
      (match xs.argmax (square (change C V)) with
       | none => w
       | some i => true :: vector (U i)) := by
  cases xs with
  | nil => exact hp
  | cons i is =>
    obtain ⟨j,hj,_,hw⟩ := maximum _ _ _ (recorded D u v C U V hd hu hv) i is
    rw [hj]
    exact tagged true hw

theorem output (hd : VertexDeterminant.Reads D s C) (hu : CutMatrix.Produces u s U)
    (hv : CutMatrix.Produces v s V) (hc : ∀ k, (c k).Emits s (rational (a k))) :
    (routine D u v c).Emits s (encodeAnswer (FromReduction.solve C a U V)) := by
  have h := SharpPoint.evaluated u v c U V a hu hv hc
  have hp := tagged false (CutAffine.collected _ _ h)
  have hb := tested D c _ C a _ hd hc h
  have he := taken hb hp (directed D u v C U V hd hu hv hp (List.finRange n))
  unfold FromReduction.solve
  dsimp only
  unfold longest
  cases ht : PointTest.check C a (RoundPoint.point a U V) <;>
    cases hi : (List.finRange n).argmax (square (change C V)) <;>
    simpa only [ht,hi,if_true,if_false,Bool.false_eq_true,encodeAnswer] using he

end FlatnessBits.SharpAnswer
