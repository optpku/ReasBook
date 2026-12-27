/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

import Mathlib.Tactic.LinearCombination
public import NumberFields_Keune_2023.Ch18.Proposition_18_111_Character
public import NumberFields_Keune_2023.Ch18.Proposition_18_111_LFunction
public import NumberFields_Keune_2023.Ch18.Remark_18_126
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Proposition 18.57 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [IsAbelianGalois K L]

theorem artinL_eq_dirichletLSeries (φ : HeightOneSpectrum (𝓞 K) → Gal(L/K))
    (χ : ExtensionCharacter K L)
    (hReciprocity : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), χ.toIdeal 𝔭.toNonZeroIdeal ≠ 0 →
      χ.toIdeal 𝔭.toNonZeroIdeal = (χ.toGalois (φ 𝔭) : ℂ)) {s : ℂ} (hs : 1 < s.re) :
    artinL φ χ s = dirichletLSeries χ.toIdeal s := by
  let b : (Ideal (𝓞 K))⁰ →* ℂ := {toFun := χ.toIdeal, map_one' := χ.map_one, map_mul' := χ.map_mul}
  have hb := dirichletLSeries_eq_euler hs b χ.norm_le_one
  change dirichletLSeries χ.toIdeal s = _ at hb
  rw [hb]
  unfold artinL
  let f (p : HeightOneSpectrum (𝓞 K)) := (1 - χ.toIdeal p.toNonZeroIdeal / (Ideal.absNorm p.asIdeal : ℂ) ^ s)⁻¹
  change (∏' p : {P : HeightOneSpectrum (𝓞 K) // χ.toIdeal P.toNonZeroIdeal ≠ 0}, _) = ∏' p, f p
  calc
    _ = ∏' p : {P : HeightOneSpectrum (𝓞 K) // χ.toIdeal P.toNonZeroIdeal ≠ 0}, f p.1 := by
      apply tprod_congr
      intro p
      dsimp [f]
      rw [hReciprocity p.1 p.2]
    _ = _ := tprod_subtype_eq_of_mulSupport_subset (by
      intro p hp
      change f p ≠ 1 at hp
      intro hz
      exact hp (by simp [f,hz]))

theorem artinL_trivial_eq_dedekindZeta (φ : HeightOneSpectrum (𝓞 K) → Gal(L/K)) {s : ℂ}
    (hs : 1 < s.re) : artinL φ (ExtensionCharacter.trivial K L) s = dedekindZeta K s := by
  rw [artinL_eq_dirichletLSeries φ (ExtensionCharacter.trivial K L) (by
    intro p hp
    simp [ExtensionCharacter.trivial]) hs]
  exact dirichletLSeries_one s hs

open Classical in

theorem artinRepresentationL_eq_dirichletLSeries [FiniteDimensional K L]
    (D : ArtinPrimeData K L) (χ : ExtensionCharacter K L)
    (hχ : ∀ p : HeightOneSpectrum (𝓞 K),
      χ.toIdeal p.toNonZeroIdeal =
        if ∀ σ ∈ (D.above p).asIdeal.inertia Gal(L/K), χ.toGalois σ = 1
        then (χ.toGalois (D.frobenius p) : ℂ) else 0)
    {s : ℂ} (hs : 1 < s.re) :
    artinRepresentationL D (artinCharacterRepresentation χ.toGalois) s =
      dirichletLSeries χ.toIdeal s := by
  classical
  let b : (Ideal (𝓞 K))⁰ →* ℂ := {
    toFun := χ.toIdeal
    map_one' := χ.map_one
    map_mul' := χ.map_mul }
  rw [show dirichletLSeries χ.toIdeal s = dirichletLSeries b s by rfl, dirichletLSeries_eq_euler hs b χ.norm_le_one]
  unfold artinRepresentationL
  apply tprod_congr
  intro p
  let ρ := artinCharacterRepresentation χ.toGalois
  let W := artinInertiaFixed D ρ p
  let ε : ℂ := χ.toGalois (D.frobenius p)
  let N : ℂ := Ideal.absNorm p.asIdeal
  have hF :
      (ρ (D.frobenius p)).restrict (artinFrobenius_preserves_inertiaFixed D ρ p) =
        ε • (LinearMap.id : Module.End ℂ W) := by
    ext x
    rfl
  change artinDetLocalFactor ((ρ (D.frobenius p)).restrict _) (Ideal.absNorm p.asIdeal) s =
      (1 - b p.toNonZeroIdeal / N ^ s)⁻¹
  rw [hF]
  unfold artinDetLocalFactor
  change (LinearMap.det (1 - (N ^ s)⁻¹ • (ε • (LinearMap.id : Module.End ℂ W))))⁻¹ = _
  have hscalar : (1 : Module.End ℂ W) - (N ^ s)⁻¹ • (ε • LinearMap.id) =
      (1 - ε / N ^ s) • LinearMap.id := by
    change (LinearMap.id : Module.End ℂ W) - (N ^ s)⁻¹ • (ε • LinearMap.id) = _
    rw [smul_smul, div_eq_mul_inv, mul_comm ε]
    simpa only [one_smul] using (sub_smul (1 : ℂ) ((N ^ s)⁻¹ * ε) (LinearMap.id : Module.End ℂ W)).symm
  rw [hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one]
  change _ = (1 - χ.toIdeal p.toNonZeroIdeal / N ^ s)⁻¹
  by_cases hh : ∀ σ ∈ (D.above p).asIdeal.inertia Gal(L/K), χ.toGalois σ = 1
  · have hW : W = ⊤ := by
      apply top_unique
      intro x _ ⟨g, hg⟩
      change (χ.toGalois g : ℂ) * x = x
      simp [hh g hg]
    have hdim : Module.finrank ℂ W = 1 := by rw [hW, finrank_top, Module.finrank_self]
    rw [hdim, pow_one, hχ, if_pos hh]
  · push Not at hh
    obtain ⟨g,hg,hng⟩ := hh
    have hW : W = ⊥ := by
      apply bot_unique
      intro x hx
      have h := hx ⟨g,hg⟩
      change (χ.toGalois g : ℂ) * x = x at h
      have ht : ((χ.toGalois g : ℂ) - 1) * x = 0 := by linear_combination h
      have hz : (χ.toGalois g : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hng (Units.ext h))
      exact (Submodule.mem_bot (R := ℂ)).mpr ((mul_eq_zero.mp ht).resolve_left hz)
    have hdim : Module.finrank ℂ W = 0 := by rw [hW, finrank_bot]
    rw [hdim, pow_zero]
    have hc : χ.toIdeal p.toNonZeroIdeal = 0 := by
      rw [hχ, if_neg]
      exact fun h ↦ hng (h _ hg)
    simp [hc]

end NumberField
