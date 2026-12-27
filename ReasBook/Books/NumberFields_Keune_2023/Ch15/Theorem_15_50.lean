/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_50_Projection
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Data.Set.Card

/-! # Theorem 15.35 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField

universe u
open NFChebotarev _root_.IntermediateField
set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

set_option maxHeartbeats 1800000 in
/-- Chebotarev's theorem. The primes with the given Frobenius conjugacy
class have density equal to its size divided by the degree. -/
theorem hasDirichletDensity_frobenius_conjugacyClass [IsGalois K L]
    (σ : L ≃ₐ[K] L) :
    HasDirichletDensity K
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
        ∃ q : Ideal (𝓞 L), q.IsMaximal ∧ q.LiesOver p ∧ (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧
            y - x ^ Ideal.absNorm p ∈ q)}
      (({τ : L ≃ₐ[K] L | IsConj σ τ}.ncard : ℝ) / Module.finrank K L) := by
  classical
  let E := fixedField (Subgroup.zpowers σ)
  have he : E.fixingSubgroup = Subgroup.zpowers σ := fixingSubgroup_fixedField _
  letI := fixed_abelian E he
  let τ := E.fixingSubgroupEquiv ⟨σ,he.symm ▸ Subgroup.mem_zpowers σ⟩
  have he' : E.fixingSubgroup = Subgroup.zpowers (τ.restrictScalars K) := he
  obtain ⟨n,hn⟩ := Subgroup.card_dvd_of_le (central σ)
  have hn' : 0 < n := Nat.pos_of_ne_zero fun hz =>
    Nat.card_pos.ne' (hn.trans (by rw [hz,mul_zero]))
  have hc (p : frobSet (τ.restrictScalars K)) :
      Nat.card {r : good E τ // project E τ r = p} = n := by
    rw [projection_card E τ he' p]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.zpowers σ))
    exact (above_card (σ := σ) p.property).trans (hn.trans (Nat.mul_comm _ _))
  have hd := count_density (project E τ) (fun r => r.property.1.2) n hn' hc (good_density E τ)
  have h1 : {ρ : Gal(L/K) | IsConj σ ρ}.ncard * Nat.card (Subgroup.centralizer {σ}) =
      Module.finrank K L := (class_card σ).trans (IsGalois.card_aut_eq_finrank K L)
  have h2 : (1:ℝ) / Module.finrank E L / n =
      ({ρ : Gal(L/K) | IsConj σ ρ}.ncard : ℝ) / Module.finrank K L := by
    rw [div_div, fixed_order E he,← Nat.cast_mul,← hn]
    apply (div_eq_div_iff (by exact_mod_cast Nat.card_pos.ne')
      (by exact_mod_cast Module.finrank_pos.ne')).mpr
    rw [one_mul,← Nat.cast_mul,h1]
  rw [← frobSet_eq σ,← h2]
  exact hd

end NumberField
