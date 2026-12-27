/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-! # Theorem 12.16 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology

namespace GaloisModule

theorem subsingleton_tateH0_and_tateH1_additive
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ) :
    Subsingleton (tateCohomology (Rep.ofAlgebraAut K L) 0) ∧
      Subsingleton (tateCohomology (Rep.ofAlgebraAut K L) (-1)) := by
  let M := Rep.ofAlgebraAut K L
  let C := tateComplex M
  have hnorm (x : L) : M.norm.toModuleCatHom x = algebraMap K L (Algebra.trace K L x) := by
    change (Representation.norm M.ρ) x = _
    rw [Representation.norm, LinearMap.sum_apply, trace_eq_sum_automorphisms (K := K)]
    rfl
  let S₀ := ShortComplex.mk M.norm.toModuleCatHom (d₀₁ M) (Rep.norm_comp_d_eq_zero M)
  let S₁ := ShortComplex.mk (d₁₀ M) M.norm.toModuleCatHom (Rep.comp_eq_zero M)
  have h₀ : S₀.Exact := (S₀.moduleCat_exact_iff_ker_sub_range).2 (fun x hx => by
    let y : L := x
    change d₀₁ M y = 0 at hx
    have hfix (g : Gal(L/K)) : g y = y := by
      have h := congrFun hx g
      simpa using sub_eq_zero.mp (show g y - y = 0 from h)
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr hfix
    obtain ⟨b, hb⟩ := Algebra.trace_surjective K L a
    exact ⟨b, by change M.norm.toModuleCatHom b = y; rw [hnorm, hb, ha]⟩)
  have h₁ : S₁.Exact := (S₁.moduleCat_exact_iff_ker_sub_range).2 (fun x hx => by
    let y : L := x
    change M.norm.toModuleCatHom y = 0 at hx
    obtain ⟨a, ha⟩ := Algebra.trace_surjective K L 1
    have ha' : (∑ g : Gal(L/K), g a) = 1 := by
      rw [← trace_eq_sum_automorphisms (K := K) a, ha, map_one]
    have hx' : (∑ g : Gal(L/K), g⁻¹ y) = 0 := by
      change (∑ g : Gal(L/K), (Equiv.inv (Gal(L/K)) g) y) = 0
      rw [Equiv.sum_comp (Equiv.inv (Gal(L/K))) (fun g => g y)]
      rw [← trace_eq_sum_automorphisms (K := K) y, ← hnorm]
      exact hx
    let d : (Gal(L/K) →₀ L) →ₗ[ℤ] L := (d₁₀ M).hom
    have dsingle (g : Gal(L/K)) (v : L) : d (Finsupp.single g v) = g⁻¹ v - v :=
      d₁₀_single M g v
    refine ⟨-(∑ g : Gal(L/K), Finsupp.single g (g a * y)), ?_⟩
    change d (-(∑ g : Gal(L/K), Finsupp.single g (g a * y))) = y
    rw [map_neg, map_sum]
    have hinv (g : Gal(L/K)) : g⁻¹ (g a) = a := g.symm_apply_apply a
    simp only [dsingle, map_mul, hinv]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx', ha',
      mul_zero, one_mul, zero_sub, neg_neg])
  have e₀ : C.sc' (-1) 0 1 ≅ S₀ := by
    refine ShortComplex.isoMk (chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M) ?_ ?_
    · change (chainsIso₀ M).hom ≫ M.norm.toModuleCatHom = M.tateNorm ≫ (cochainsIso₀ M).hom
      simp [Rep.tateNorm]
    · exact comp_d₀₁_eq M
  have e₁ : C.sc' (-2) (-1) 0 ≅ S₁ := by
    refine ShortComplex.isoMk (chainsIso₁ M) (chainsIso₀ M) (cochainsIso₀ M) ?_ ?_
    · exact comp_d₁₀_eq M
    · change (chainsIso₀ M).hom ≫ M.norm.toModuleCatHom = M.tateNorm ≫ (cochainsIso₀ M).hom
      simp [Rep.tateNorm]
  have z₀ : C.ExactAt 0 := (C.exactAt_iff' (-1) 0 1 (by simp) (by simp)).2
    ((ShortComplex.exact_iff_of_iso e₀).mpr h₀)
  have z₁ : C.ExactAt (-1) := (C.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).2
    ((ShortComplex.exact_iff_of_iso e₁).mpr h₁)
  exact ⟨ModuleCat.subsingleton_of_isZero z₀.isZero_homology,
    ModuleCat.subsingleton_of_isZero z₁.isZero_homology⟩

end GaloisModule
