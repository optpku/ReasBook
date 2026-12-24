/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open scoped Pointwise

universe u

namespace Set

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- Text 1.0.3: a subset of a real vector space is the nonempty carrier of a real affine
subspace exactly when it is nonempty and equal to its affine span. -/
theorem exists_nonempty_affineSubspace_iff_nonempty_eq_affineSpan (C : Set X) :
    (∃ S : AffineSubspace ℝ X, (S : Set X) = C ∧ (S : Set X).Nonempty) ↔
      C.Nonempty ∧ (affineSpan ℝ C : Set X) = C := by
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact ⟨hS, by simp⟩
  · rintro ⟨hC, hCspan⟩
    exact ⟨affineSpan ℝ C, hCspan, hC.affineSpan ℝ⟩

/-- A subset of a real vector space is the nonempty carrier of an affine subspace exactly when it
is nonempty and closed under binary affine combinations. -/
theorem exists_nonempty_affineSubspace_iff_nonempty_lineMap_mem (C : Set X) :
    (∃ S : AffineSubspace ℝ X, (S : Set X) = C ∧ (S : Set X).Nonempty) ↔
      C.Nonempty ∧
        ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → ∀ t : ℝ, AffineMap.lineMap x y t ∈ C := by
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact ⟨hS, fun x y hx hy t ↦ AffineMap.lineMap_mem t hx hy⟩
  · rintro ⟨hC, hline⟩
    -- `c • (p₁ - p₂) + p₃` is the midpoint of a point on the line through `p₂, p₁` and a point on
    -- the line through `p₂, p₃`.
    refine ⟨⟨C, fun c p₁ p₂ p₃ h₁ h₂ h₃ ↦ ?_⟩, rfl, hC⟩
    have h := hline (hline h₂ h₁ (2 * c)) (hline h₂ h₃ 2) (1 / 2)
    have heq : AffineMap.lineMap (AffineMap.lineMap p₂ p₁ (2 * c)) (AffineMap.lineMap p₂ p₃ (2 : ℝ))
        (1 / 2 : ℝ) = c • (p₁ -ᵥ p₂) +ᵥ p₃ := by
      simp only [AffineMap.lineMap_apply_module, vsub_eq_sub, vadd_eq_add]
      module
    rwa [heq] at h

/-- A subset of a real vector space is the nonempty carrier of an affine subspace exactly when it
is nonempty and stable under binary affine combinations. -/
-- Proof sketch: identify nonempty affine subsets with nonempty carriers of `AffineSubspace ℝ X`
-- and rewrite binary affine combinations with `AffineMap.lineMap_apply_module`.
theorem exists_nonempty_affineSubspace_iff_ne_empty_eq_smul_add (C : Set X) :
    (∃ S : AffineSubspace ℝ X, (S : Set X) = C ∧ (S : Set X).Nonempty) ↔
      C ≠ ∅ ∧ ∀ t : ℝ, C = t • C + (1 - t) • C := by
  rw [exists_nonempty_affineSubspace_iff_nonempty_lineMap_mem, ← Set.nonempty_iff_ne_empty]
  refine and_congr_right fun _ ↦ ⟨fun hline t ↦ Set.Subset.antisymm (fun x hx ↦ ?_) ?_,
    fun hC x y hx hy t ↦ ?_⟩
  · exact Set.mem_add.2 ⟨t • x, Set.smul_mem_smul_set hx, (1 - t) • x,
      Set.smul_mem_smul_set hx, by rw [← add_smul, add_sub_cancel, one_smul]⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have h := hline hy hx t
    rw [AffineMap.lineMap_apply_module, add_comm] at h
    exact h
  · rw [hC t, AffineMap.lineMap_apply_module, add_comm]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)

end Set
