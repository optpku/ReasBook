/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutFraction

namespace FlatnessBits.CutDot
open Binary BitRoutine RowArithmetic ScaledInequality
attribute [local irreducible] mul CutFraction.normalize cell
variable {n : ℕ} {s : Bits}

def denominatorCode (a : Fin n → BitRoutine) :=
  product (fun i => (a i).seq den) (List.finRange n)

def routine (a b : Fin n → BitRoutine) :=
  CutFraction.normalize (CutMatrix.dot (fun i => mul (cell a i) (b i))) (denominatorCode a)

def denominatorValue (v : Fin n → ℚ) := ∏ i, (v i).den

theorem emittedDen (a : Fin n → BitRoutine) (v : Fin n → ℚ)
    (ha : ∀ i, (a i).Emits s (rational (v i))) :
    (denominatorCode a).Emits s (integer (denominatorValue v)) := by
  rw [denominatorValue,Nat.cast_prod,Fin.prod_univ_def]
  exact multiplied_all _ _ (fun i => chain (ha i) (denominator _)) _

theorem cancel (v : Fin n → ℚ) (z : Fin n → ℤ) :
    (((∑ i, entry v i * z i : ℤ) : ℚ) / denominatorValue v) =
      ∑ i, v i * (z i : ℚ) := by
  have he : (denominatorValue v : ℚ) = scale v := by rw [denominatorValue,Nat.cast_prod,scale]
  rw [he,div_eq_iff (positive v).ne',Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,same]
  ring

theorem computes (a b : Fin n → BitRoutine) (v : Fin n → ℚ) (z : Fin n → ℤ)
    (ha : ∀ i, (a i).Emits s (rational (v i))) (hb : ∀ i, (b i).Emits s (integer (z i))) :
    (routine a b).Emits s (rational (∑ i, v i * (z i : ℚ))) := by
  rw [← cancel]
  have hd : denominatorValue v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (v i).den_ne_zero
  exact CutFraction.reduced (CutMatrix.aggregate _ (fun i => entry v i * z i)
    (fun i => multiplied (emitted a v ha i) (hb i))) (emittedDen a v ha) hd

end FlatnessBits.CutDot
