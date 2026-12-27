/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingScale
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingShift
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingBoundary
public import NumberFields_Keune_2023.Ch8.Notation_8_18
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_PartialZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section

universe u

open Filter
open scoped NumberField
open scoped Asymptotics

open scoped Pointwise nonZeroDivisors
open Asymptotics
namespace NumberField.Ideal
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units

set_option maxHeartbeats 1800000 in
lemma total_asymptotic (K : Type u) [Field K] [NumberField K] (κ : ℝ) (a : ℝ)
    (h : ∀ C : ClassGroup (𝓞 K),
      (fun n : ℕ => (countOfNormLeInClass K C n : ℝ) - κ * n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    (fun n : ℕ =>
      (countOfNormLe K n : ℝ) - (κ * (classNumber K : ℝ)) * n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ a) := by
  have hs :
      (fun n : ℕ => ∑ C : ClassGroup (𝓞 K),
        ((countOfNormLeInClass K C n : ℝ) - κ * n))
          =O[atTop] (fun n : ℕ => (n : ℝ) ^ a) := by
    exact Asymptotics.IsBigO.sum
      (s := Finset.univ)
      (A := fun (C : ClassGroup (𝓞 K)) (n : ℕ) =>
        (countOfNormLeInClass K C n : ℝ) - κ * n)
      (fun C _ => h C)
  have heq :
      (fun n : ℕ =>
        (countOfNormLe K n : ℝ) - (κ * (classNumber K : ℝ)) * n) =
      (fun n : ℕ => ∑ C : ClassGroup (𝓞 K),
        ((countOfNormLeInClass K C n : ℝ) - κ * n)) := by
    funext n
    rw [countOfNormLe_eq_sum_inClass K n, Nat.cast_sum,
      Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    unfold NumberField.classNumber
    ring
  rw [heq]
  exact hs

set_option maxHeartbeats 1800000 in
/-- For a number field `K` of degree `d = Module.finrank ℚ K` and an ideal class `C` of `K`, the
class-wise ideal count satisfies
`J_C(N) = κ * N + O(N ^ (1 - 1 / d))`, where `κ = NumberField.partialZetaResidue K`. -/
theorem countOfNormLeInClass_isBigO_sub_partialZetaResidue_mul (K : Type u) [Field K]
    [NumberField K] (C : ClassGroup (𝓞 K)) :
    (fun N : ℕ ↦ (countOfNormLeInClass K C N : ℝ) - partialZetaResidue K * N) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  let L := idealLattice K (FractionalIdeal.mk0 K J)
  let G := fun r : ℝ => Nat.card {l : L // (l : mixedSpace K) ∈ r • normLeOne K}
  refine grid_to_rate (countOfNormLeInClass K C) G (partialZetaResidue K)
    (Module.finrank ℚ K) (torsionOrder K) (_root_.Ideal.absNorm J.val)
    (Module.finrank_pos) (torsionOrder_pos K)
    (_root_.Ideal.absNorm_pos_of_nonZeroDivisors J) ?_ ?_ ?_
  · refine ((tendsto_norm_le_and_mk_eq_div_atTop K C).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, countOfNormLeInClass_eq_card]
  · intro n r hr he
    rw [countOfNormLeInClass_eq_card]
    exact class_grid K C J hJ n r hr he
  · have h := LatticeEstimate.double_bound L (normLeOne K)
      (isBounded_normLeOne K) (thin_frontier_normLeOne K)
    rw [ZLattice.rank ℝ L, mixedEmbedding.finrank] at h
    exact h

set_option maxHeartbeats 1800000 in
/-- For a number field `K` of degree `d = Module.finrank ℚ K`, the total ideal count satisfies
`J_K(N) = h(K) * κ * N + O(N ^ (1 - 1 / d))`, where `h(K) * κ` is
`NumberField.dedekindZeta_residue K`. -/
theorem countOfNormLe_isBigO_sub_dedekindZetaResidue_mul (K : Type u) [Field K]
    [NumberField K] :
    (fun N : ℕ ↦ (countOfNormLe K N : ℝ) - dedekindZeta_residue K * N) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := by
  have hd : dedekindZeta_residue K = partialZetaResidue K * (classNumber K : ℝ) := by
    unfold dedekindZeta_residue partialZetaResidue
    rw [div_mul_eq_mul_div]
  rw [hd]
  exact total_asymptotic K _ _ (countOfNormLeInClass_isBigO_sub_partialZetaResidue_mul K)

end NumberField.Ideal
