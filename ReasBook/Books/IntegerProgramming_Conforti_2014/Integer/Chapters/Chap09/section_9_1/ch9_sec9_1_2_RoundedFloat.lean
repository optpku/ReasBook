/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedBudget

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type}

def down (p : ℕ) (q : ℚ) := Rat.divInt ⌊q * 2 ^ p⌋ ((2 : ℤ) ^ p)

theorem down_eq (p : ℕ) (q : ℚ) : down p q = Precision.down p (q : ℝ) := by
  unfold down Precision.down
  rw [← Rat.floor_cast (α := ℝ) (q * 2 ^ p)]
  push_cast
  rfl

def trim (p : ℕ) (T : State ι) : State ι :=
  (T.1.map (down p), fun i => down p (T.2 i))

def Close (T U : State ι) (δ : ℝ) :=
  (∀ i j, |(realMat U.1 - realMat T.1) i j| ≤ δ) ∧
  (∀ i, |(col U.2 - col T.2) i| ≤ δ)

theorem err (p : ℕ) (q : ℚ) : |(down p q : ℝ) - q| ≤ grid p := by
  rw [down_eq,grid,← one_div]
  exact Precision.down_error _ _

theorem close {p r : ℕ} (hr : r ≤ p) (T : State ι) : Close T (trim p T) (grid r) := by
  have h : grid p ≤ grid r := by unfold grid; gcongr; norm_num
  exact ⟨fun i j => (err p (T.1 i j)).trans h,fun i => (err p (T.2 i)).trans h⟩

end FlatnessBits.Rounded
