/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_14_InfiniteLocalNorm
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Lemma 14.4 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

namespace InfinitePlace

def normUnitsOneUnitsSubgroup (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (v : InfinitePlace K) : Subgroup Kˣ :=
  normUnitsSubgroup K L ⊔ oneUnitsInK v

abbrev normUnitsOneUnitsQuotient (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : InfinitePlace K) : Type u :=
  Kˣ ⧸ normUnitsOneUnitsSubgroup K L v

theorem mem_normUnitsOneUnitsSubgroup_iff (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : InfinitePlace K) {α : Kˣ} :
    α ∈ normUnitsOneUnitsSubgroup K L v ↔
      ∃ a ∈ normUnitsSubgroup K L, ∃ b ∈ oneUnitsInK v, α = a * b := by
  rw [normUnitsOneUnitsSubgroup, Subgroup.mem_sup]
  simp only [eq_comm]

theorem normUnitsSubgroup_le_comap_localNormSubgroup (K L : Type u) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] :
    normUnitsSubgroup K L ≤
      (localNormSubgroup v w).comap (Units.map (algebraMap K (v.Completion))) := by
  rintro _ ⟨a, rfl⟩
  exact exists_localNorm_eq_of_norm v w a

theorem normUnitsOneUnitsSubgroup_le_comap_localNormSubgroup (K L : Type u) [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K)
    (w : InfinitePlace L) [w.1.LiesOver v.1] :
    normUnitsOneUnitsSubgroup K L v ≤
      (localNormSubgroup v w).comap (Units.map (algebraMap K (v.Completion))) := by
  apply sup_le (normUnitsSubgroup_le_comap_localNormSubgroup K L v w)
  intro a ha
  exact oneUnits_le_localNormSubgroup v w ha

def normQuotientMap (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    normUnitsOneUnitsQuotient K L v →* localNormQuotient v w :=
  QuotientGroup.map (normUnitsOneUnitsSubgroup K L v) (localNormSubgroup v w)
    (Units.map (algebraMap K (v.Completion)))
    (normUnitsOneUnitsSubgroup_le_comap_localNormSubgroup K L v w)

theorem normQuotientMap_mk (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] (α : Kˣ) :
    normQuotientMap K L v w (QuotientGroup.mk α : normUnitsOneUnitsQuotient K L v) =
      (QuotientGroup.mk (Units.map (algebraMap K (v.Completion)) α) :
        localNormQuotient v w) := by
  rfl

theorem bijective_normQuotientMap (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Function.Bijective (normQuotientMap K L v w) := by
  classical
  let A := normUnitsOneUnitsSubgroup K L v
  let B := localNormSubgroup v w
  let f : Kˣ →* (v.Completion)ˣ := Units.map (algebraMap K v.Completion)
  let F := normQuotientMap K L v w
  have hmemA (x : Kˣ) : QuotientGroup.mk' A x = 1 ↔ x ∈ A := by
    change x ∈ (QuotientGroup.mk' A).ker ↔ x ∈ A
    rw [QuotientGroup.ker_mk']
  have hmemB (y : (v.Completion)ˣ) : QuotientGroup.mk' B y = 1 ↔ y ∈ B := by
    change y ∈ (QuotientGroup.mk' B).ker ↔ y ∈ B
    rw [QuotientGroup.ker_mk']
  have hsq (x : Kˣ) : F (QuotientGroup.mk' A x) = QuotientGroup.mk' B (f x) := rfl
  have hker (x : Kˣ) (hx : f x ∈ B) : x ∈ A := by
    by_cases hv : v.IsReal
    · by_cases hw : w.IsReal
      · obtain ⟨a, ha⟩ := exists_negative_norm_of_real_real v w hv hw
        let n : Kˣ := Units.map (Algebra.norm K) a
        have hn : n ∈ A := (show normUnitsSubgroup K L ≤ A from le_sup_left) ⟨a,rfl⟩
        have hp (z : Kˣ) : z ∈ oneUnitsInK v ↔ 0 < v.embedding_of_isReal hv (z : K) := by
          rw [mem_oneUnitsInK_iff]
          constructor
          · intro h
            have h' := h hv
            change 0 < Completion.extensionEmbeddingOfIsReal hv (↑((WithAbs.equiv v.1).symm (z : K)) : v.Completion) at h'
            rwa [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply] at h'
          · intro h hv'
            change 0 < Completion.extensionEmbeddingOfIsReal hv' (↑((WithAbs.equiv v.1).symm (z : K)) : v.Completion)
            rwa [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply]
        have hne : v.embedding_of_isReal hv (x : K) ≠ 0 :=
          (map_ne_zero _).mpr x.ne_zero
        rcases lt_or_gt_of_ne hne with h | h
        · have hxn : x * n ∈ oneUnitsInK v := by
            apply (hp _).mpr
            rw [Units.val_mul, map_mul]
            exact mul_pos_of_neg_of_neg h ha
          have h₁ : x * n ∈ A := (show oneUnitsInK v ≤ A from le_sup_right) hxn
          simpa using A.mul_mem h₁ (A.inv_mem hn)
        · exact (show oneUnitsInK v ≤ A from le_sup_right) ((hp x).mpr h)
      · change f x ∈ localNormSubgroup v w at hx
        rw [localNormSubgroup_eq_oneUnits_of_real_complex v w hv (not_isReal_iff_isComplex.mp hw)] at hx
        exact (show oneUnitsInK v ≤ A from le_sup_right) hx
    · apply (show oneUnitsInK v ≤ A from le_sup_right)
      exact fun hv' ↦ (hv hv').elim
  have hrep (y : (v.Completion)ˣ) : ∃ x : Kˣ, f x / y ∈ B := by
    by_cases hv : v.IsReal
    · by_cases hy : 0 < Completion.extensionEmbeddingOfIsReal hv (y : v.Completion)
      · refine ⟨1, oneUnits_le_localNormSubgroup v w ?_⟩
        intro hv'
        simpa [map_one, Units.val_div_eq_div_val, map_div₀] using inv_pos.mpr hy
      · have hneg : Completion.extensionEmbeddingOfIsReal hv (y : v.Completion) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hy) ((map_ne_zero _).mpr y.ne_zero)
        refine ⟨-1, oneUnits_le_localNormSubgroup v w ?_⟩
        intro hv'
        simp only [f, Units.val_div_eq_div_val, Units.coe_map, Units.val_neg, Units.val_one, map_div₀]
        exact div_pos_of_neg_of_neg (by norm_num) hneg
    · exact ⟨1, oneUnits_le_localNormSubgroup v w (fun hv' ↦ (hv hv').elim)⟩
  constructor
  · have htriv (z : Kˣ ⧸ A) (hz : F z = 1) : z = 1 := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A z
      rw [hsq] at hz
      exact (hmemA x).mpr (hker x ((hmemB (f x)).mp hz))
    intro x y hxy
    apply div_eq_one.mp
    apply htriv
    change F x = F y at hxy
    rw [map_div, hxy]
    exact div_eq_one.mpr rfl
  · intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective B z
    obtain ⟨x, hx⟩ := hrep y
    refine ⟨QuotientGroup.mk' A x, ?_⟩
    rw [hsq]
    apply div_eq_one.mp
    rw [← map_div]
    exact (hmemB (f x / y)).mpr hx

theorem surjective_normQuotientMap (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Function.Surjective (normQuotientMap K L v w) := (bijective_normQuotientMap K L v w).2

theorem injective_normQuotientMap (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Function.Injective (normQuotientMap K L v w) := (bijective_normQuotientMap K L v w).1

theorem exists_mulEquiv_normQuotient (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Nonempty (normUnitsOneUnitsQuotient K L v ≃* localNormQuotient v w) := ⟨MulEquiv.ofBijective _ (bijective_normQuotientMap K L v w)⟩

end InfinitePlace

end NumberField
