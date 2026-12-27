/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Lemma 5.33 · Keune, *Number Fields* -/

@[expose] public section

open Matrix

namespace Matrix

theorem rank_eq_card_sub_one_of_sum_eq_zero_of_pos_diagonal_of_offDiag_neg
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hpos : ∀ i, 0 < A i i) (hneg : ∀ i j, i ≠ j → A i j < 0)
    (hsum : ∀ i, ∑ j, A i j = 0) :
    A.rank = m - 1 := by
  classical
  cases m with
  | zero => simpa using A.rank_le_card_width
  | succ n =>
    let v : Fin (n + 1) → ℝ := fun _ => 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [v] at this
    have hker : LinearMap.ker A.mulVecLin = Submodule.span ℝ {v} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
        have hrow := congrFun (LinearMap.mem_ker.mp hx) i
        change ∑ j, A i j * x j = 0 at hrow
        have hsum' : ∑ j, A i j * (x j - x i) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, hsum,
            zero_mul, sub_zero]
        have hnonneg (j : Fin (n + 1)) : 0 ≤ A i j * (x j - x i) := by
          by_cases he : i = j
          · simp [he]
          · exact mul_nonneg_of_nonpos_of_nonpos (hneg i j he).le (sub_nonpos.mpr (hi j (Finset.mem_univ _)))
        have hconst : x = x i • v := by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, v, mul_one]
          by_cases he : i = j
          · exact congrArg x he.symm
          · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum' j (Finset.mem_univ _)
            exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hneg i j he).ne)
        exact hconst ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · apply Submodule.span_le.mpr
        rintro _ ⟨rfl⟩
        apply LinearMap.mem_ker.mpr
        funext i
        change ∑ j, A i j * 1 = 0
        simpa using hsum i
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker, finrank_span_singleton hv] at h
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = _
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega

end Matrix
