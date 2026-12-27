/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_36_Units
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-! # Theorem 12.17 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology Additive

namespace GaloisModule

variable (K : Type) (L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

theorem tateH0_units_iso_quotient_norm (σ : Gal(L/K))
    (hσ : ∀ x : Gal(L/K), x ∈ Subgroup.zpowers σ) :
    Nonempty (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0 ≅
      ModuleCat.of ℤ (Additive (Kˣ ⧸ norm_subgroup K L))) := by
  let M := Rep.ofAlgebraAutOnUnits K L
  let C := tateComplex M
  let ι : Kˣ →* Lˣ := Units.map (algebraMap K L : K →* L)
  let S := ShortComplex.mk M.norm.toModuleCatHom (d₀₁ M) (Rep.norm_comp_d_eq_zero M)
  let ker := LinearMap.ker S.g.hom
  have hnorm (u : Lˣ) : M.norm.toModuleCatHom (ofMul u) = ofMul (ι (norm_units K L u)) := by
    apply Additive.toMul.injective
    apply Units.ext
    change ((show Additive Lˣ from M.norm.toModuleCatHom (ofMul u)).toMul : L) =
      algebraMap K L (Algebra.norm K (u : L))
    exact groupCohomology.norm_ofAlgebraAutOnUnits_eq (K := K) u
  have hfix (x : Kˣ) : ofMul (ι x) ∈ ker := by
    change d₀₁ M (ofMul (ι x)) = 0
    funext g
    rw [d₀₁_hom_apply]
    apply sub_eq_zero.mpr
    apply Additive.toMul.injective
    apply Units.ext
    exact g.commutes (x : K)
  let f : Additive Kˣ →ₗ[ℤ] ker :=
    ι.toAdditive.toIntLinearMap.codRestrict ker (fun x => hfix x.toMul)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Additive.toMul.injective
      apply Units.ext
      apply (algebraMap K L).injective
      exact congrArg (fun z : ker => (((show Additive Lˣ from z.val).toMul : Lˣ) : L)) h
    · intro x
      let z : Additive Lˣ := x.val
      have hx : d₀₁ M x.val = 0 := x.property
      have h (g : Gal(L/K)) : g ((z.toMul : Lˣ) : L) = z.toMul := by
        have eq := congrFun hx g
        rw [d₀₁_hom_apply] at eq
        exact congrArg (fun a : M => (((show Additive Lˣ from a).toMul : Lˣ) : L)) (sub_eq_zero.mp eq)
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr h
      have ha' : a ≠ 0 := by
        intro hzero
        rw [hzero, map_zero] at ha
        exact z.toMul.ne_zero ha.symm
      exact ⟨ofMul (Units.mk0 a ha'), Subtype.ext (Additive.toMul.injective (Units.ext ha))⟩
  let E := LinearEquiv.ofBijective f hf
  let Q : Submodule ℤ (Additive Kˣ) := LinearMap.range (norm_units K L).toAdditive.toIntLinearMap
  let R := LinearMap.range S.moduleCatToCycles
  have hmap : Q.map E.toLinearMap = R := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, Subtype.ext ?_⟩
      exact hnorm u.toMul
    · rintro ⟨u, rfl⟩
      refine ⟨ofMul (norm_units K L u.toMul), ⟨u, rfl⟩, Subtype.ext ?_⟩
      exact (hnorm u.toMul).symm
  have e₀ : C.sc' (-1) 0 1 ≅ S := by
    refine ShortComplex.isoMk (chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M) ?_ ?_
    · change (chainsIso₀ M).hom ≫ M.norm.toModuleCatHom = M.tateNorm ≫ (cochainsIso₀ M).hom
      simp [Rep.tateNorm]
    · exact comp_d₀₁_eq M
  have e₁ : C.homology 0 ≅ S.homology :=
    ShortComplex.homologyMapIso (C.isoSc' (-1) 0 1 (by simp) (by simp) ≪≫ e₀)
  have e₂ : S.homology ≅ ModuleCat.of ℤ (Additive Kˣ ⧸ Q) :=
    S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv Q R E hmap).symm.toModuleIso
  exact ⟨e₁ ≪≫ e₂⟩

theorem subsingleton_tateH1_units (σ : Gal(L/K))
    (hσ : ∀ x : Gal(L/K), x ∈ Subgroup.zpowers σ) :
    Subsingleton (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) := by
  letI : IsCyclic (Gal(L/K)) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨σ, eq_top_iff.mpr fun g _ => hσ g⟩
  let M := Rep.ofAlgebraAutOnUnits K L
  let C := tateComplex M
  let S := ShortComplex.mk (d₁₀ M) M.norm.toModuleCatHom (Rep.comp_eq_zero M)
  have h₁ : S.Exact := (S.moduleCat_exact_iff_ker_sub_range).2 (fun x hx => by
    let y : Additive Lˣ := x
    change M.norm.toModuleCatHom y = 0 at hx
    have hx' : Algebra.norm K (y.toMul : L) = 1 := by
      have ht := groupCohomology.norm_ofAlgebraAutOnUnits_eq (K := K) y.toMul
      change ((show Additive Lˣ from M.norm.toModuleCatHom y).toMul : L) =
        algebraMap K L (Algebra.norm K (y.toMul : L)) at ht
      have hy₀ : (show Additive Lˣ from M.norm.toModuleCatHom y) = 0 := hx
      rw [hy₀] at ht
      exact (algebraMap K L).injective (ht.symm.trans (map_one _).symm)
    obtain ⟨u, hu⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hx'
    refine ⟨-Finsupp.single σ⁻¹ (ofMul u), ?_⟩
    let d : (Gal(L/K) →₀ Additive Lˣ) →ₗ[ℤ] Additive Lˣ := (d₁₀ M).hom
    have dsingle : d (Finsupp.single σ⁻¹ (ofMul u)) =
        (show Additive Lˣ from M.ρ σ (ofMul u)) - ofMul u := by
      have h := d₁₀_single M σ⁻¹ (ofMul u)
      rw [inv_inv] at h
      exact h
    change d (-Finsupp.single σ⁻¹ (ofMul u)) = y
    rw [map_neg, dsingle, neg_sub]
    apply Additive.toMul.injective
    apply Units.ext
    change ((ofMul u - (show Additive Lˣ from M.ρ σ (ofMul u))).toMul : L) =
      (y.toMul : L)
    rw [toMul_sub, Units.val_div_eq_div_val]
    change (u : L) / σ (u : L) = (y.toMul : L)
    exact hu)
  have e : C.sc' (-2) (-1) 0 ≅ S := by
    refine ShortComplex.isoMk (chainsIso₁ M) (chainsIso₀ M) (cochainsIso₀ M) ?_ ?_
    · exact comp_d₁₀_eq M
    · change (chainsIso₀ M).hom ≫ M.norm.toModuleCatHom = M.tateNorm ≫ (cochainsIso₀ M).hom
      simp [Rep.tateNorm]
  have z : C.ExactAt (-1) := (C.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).2
    ((ShortComplex.exact_iff_of_iso e).mpr h₁)
  exact ModuleCat.subsingleton_of_isZero z.isZero_homology

end GaloisModule
