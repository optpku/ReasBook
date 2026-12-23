/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_5_5
import Mathlib.Tactic.Recall

/- The ordered spectrum on p. 279 uses λ₁ ≥ ⋯ ≥ λₙ > 0. The first
branch implies positivity of the smallest scaled eigenvalue automatically.
The other two branches retain it as an explicit hypothesis. -/
open Matrix
noncomputable section
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-047-L44
recall _root_.ssvmInverseUpdate_self_eigenvalues_case_ge_one {R : MatrixN} (hR : R.IsHermitian) (r : Point)
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hLast : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)

-- S-047-L62
recall _root_.ssvmInverseUpdate_self_eigenvalues_case_le_one {R : MatrixN} (hR : R.IsHermitian) (r : Point)
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos : 0 < γ * hR.eigenvalues₀
      (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩))
    (hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ 1

-- S-047-L97
recall _root_.ssvmInverseUpdate_self_eigenvalues_case_crossing_one {R : MatrixN} (hR : R.IsHermitian) (r : Point)
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos : 0 < γ * hR.eigenvalues₀
      (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩))
    (hLast : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤ 1)
    (hFirst : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩))
    (k : ℕ) (hk : k + 1 < n)
    (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
    (hCrossUpper : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, Nat.lt_trans hj hk⟩) ≤
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ≤
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩)) ∧
      1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
              (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩)) ∧
                (hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∨
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) = 1)

end
end
