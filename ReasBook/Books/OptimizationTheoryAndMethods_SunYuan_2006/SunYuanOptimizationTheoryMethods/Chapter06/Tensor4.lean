/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign
import ReasLib.Analysis.InnerProductSpace.FourthOrderTensor

noncomputable section

open scoped BigOperators

#check @_root_.Tensor4

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace Tensor4

#check @_root_.Tensor4.Flattened

#check @_root_.Tensor4.rankOne


open scoped Tensor4

#check @_root_.Tensor4.rankOne_apply

#check @_root_.Tensor4.apply

#check @_root_.Tensor4.apply_eq

#check @_root_.Tensor4.apply_rankOne

#check @_root_.Tensor4.flatten

#check @_root_.Tensor4.flatten_apply

#check @_root_.Tensor4.frobeniusNorm

#check @_root_.Tensor4.frobeniusNorm_eq_flatten_norm

/-- Unfolding `V.frobeniusNorm` gives the ambient `ℓ²` norm on the tensor coordinates through the
canonical flattening owner. -/
theorem frobeniusNorm_eq (V : _root_.Tensor4 n) :
    V.frobeniusNorm = ‖flatten V‖ :=
  frobeniusNorm_eq_flatten_norm V

#check @_root_.Tensor4.IsSymmetric

/-- Helper for Tensor4: the three adjacent coordinate symmetries imply invariance under each
generator `Equiv.swap t.castSucc t.succ` of `Perm (Fin 4)`. -/
lemma adjacentSwapInvariant
    (V : _root_.Tensor4 n)
    (h01 : ∀ i j k l, V i j k l = V j i k l)
    (h12 : ∀ i j k l, V i j k l = V i k j l)
    (h23 : ∀ i j k l, V i j k l = V i j l k)
    (t : Fin 3) (idx : Fin 4 → Fin n) :
    V (idx ((Equiv.swap t.castSucc t.succ) 0))
      (idx ((Equiv.swap t.castSucc t.succ) 1))
      (idx ((Equiv.swap t.castSucc t.succ) 2))
      (idx ((Equiv.swap t.castSucc t.succ) 3)) =
      V (idx 0) (idx 1) (idx 2) (idx 3) := by
  -- Each generator is one of the three adjacent swaps from the statement, so `fin_cases`
  -- reduces directly to the corresponding hypothesis.
  fin_cases t
  · simpa [Equiv.swap_apply_def] using (h01 (idx 0) (idx 1) (idx 2) (idx 3)).symm
  · simpa [Equiv.swap_apply_def] using (h12 (idx 0) (idx 1) (idx 2) (idx 3)).symm
  · simpa [Equiv.swap_apply_def] using (h23 (idx 0) (idx 1) (idx 2) (idx 3)).symm

/-- Helper for Tensor4: permutation invariance is closed under multiplying permutations in
`Perm (Fin 4)`. -/
lemma permInvariantMul
    (V : _root_.Tensor4 n)
    {σ τ : Equiv.Perm (Fin 4)}
    (hσ : ∀ idx : Fin 4 → Fin n,
      V (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3))
    (hτ : ∀ idx : Fin 4 → Fin n,
      V (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) (idx (τ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3)) :
    ∀ idx : Fin 4 → Fin n,
      V (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2)) (idx ((σ * τ) 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3) := by
  intro idx
  -- Apply invariance under the right factor to the reindexed coordinates, then under the left.
  calc
    V (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2)) (idx ((σ * τ) 3))
        = V ((idx ∘ σ) (τ 0)) ((idx ∘ σ) (τ 1)) ((idx ∘ σ) (τ 2)) ((idx ∘ σ) (τ 3)) := by
            simp [Equiv.Perm.mul_apply, Function.comp_apply]
    _ = V ((idx ∘ σ) 0) ((idx ∘ σ) 1) ((idx ∘ σ) 2) ((idx ∘ σ) 3) :=
          hτ (idx ∘ σ)
    _ = V (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) := rfl
    _ = V (idx 0) (idx 1) (idx 2) (idx 3) := hσ idx

/-- Helper for Tensor4: invariance under the three adjacent transpositions already gives full
`Tensor4.IsSymmetric`. -/
lemma isSymmetricOfAdjacentTranspositions
    (V : _root_.Tensor4 n)
    (h01 : ∀ i j k l, V i j k l = V j i k l)
    (h12 : ∀ i j k l, V i j k l = V i k j l)
    (h23 : ∀ i j k l, V i j k l = V i j l k) :
    IsSymmetric V := by
  intro σ idx
  have hgen :
      σ ∈ Submonoid.closure (Set.range fun t : Fin 3 ↦ Equiv.swap t.castSucc t.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ 3]
    simp
  -- The adjacent swaps generate the whole permutation group, and the invariance predicate is
  -- closed under those generators, the identity, and multiplication.
  exact Submonoid.closure_induction
    (s := Set.range fun t : Fin 3 ↦ Equiv.swap t.castSucc t.succ)
    (motive := fun τ _ ↦ ∀ idx : Fin 4 → Fin n,
      V (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) (idx (τ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3))
    (fun τ hτ idx => by
      rcases hτ with ⟨t, rfl⟩
      exact adjacentSwapInvariant V h01 h12 h23 t idx)
    (by
      intro idx
      rfl)
    (fun τ υ hτ hυ hτinv hυinv idx => permInvariantMul V hτinv hυinv idx)
    hgen idx

#check @_root_.Tensor4.isSymmetric_iff_adjacent_transpositions

end Tensor4

end
