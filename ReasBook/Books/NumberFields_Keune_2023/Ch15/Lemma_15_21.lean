/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.KummerExtension

@[expose] public section

noncomputable section

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem kummerRatio_val (σ : Gal(L/K)) (β : Lˣ) :
    ((σ • β / β : Lˣ) : L) = σ (β : L) / (β : L) := by
  rw [Units.val_div_eq_div_val]
  rfl

theorem kummerRatio_mem {n : ℕ} (β : Lˣ)
    (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) (σ : Gal(L/K)) :
    σ • β / β ∈ rootsOfUnity n L := by
  rw [mem_rootsOfUnity']
  rw [kummerRatio_val]
  obtain ⟨a, ha⟩ := hβ
  rw [div_pow, ← map_pow, ← ha, σ.commutes, div_self]
  exact ha ▸ pow_ne_zero n β.ne_zero

theorem kummerRatio_mem_base {n : ℕ} (hζ : (primitiveRoots n K).Nonempty)
    (β : Lˣ) (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) (σ : Gal(L/K)) :
    σ • β / β ∈ (rootsOfUnity n K).map (Units.map (algebraMap K L).toMonoidHom) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    subst n
    simpa only [primitiveRoots_zero, Finset.not_nonempty_empty] using hζ
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨ζ, hζ⟩ := hζ
  have heq : (rootsOfUnity n K).map (Units.map (algebraMap K L).toMonoidHom) =
      rootsOfUnity n L :=
    ((mem_primitiveRoots hn).mp hζ).map_rootsOfUnity (f := algebraMap K L)
      (algebraMap K L).injective
  rw [heq]
  exact kummerRatio_mem β hβ σ

noncomputable def kummerChar {n : ℕ} [IsAbelianGalois K L]
    (hExp : ∀ σ : Gal(L/K), σ ^ n = 1) (hζ : (primitiveRoots n K).Nonempty) (β : Lˣ)
    (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) : Gal(L/K) →* rootsOfUnity n L where
  toFun σ := ⟨σ • β / β, kummerRatio_mem β hβ σ⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Gal(L/K)) • β / β = 1
    rw [one_smul, div_self']
  map_mul' σ τ := by
    apply Subtype.ext
    apply Units.ext
    change (↑((σ * τ) • β / β) : L) = ↑(σ • β / β) * ↑(τ • β / β)
    simp only [kummerRatio_val, AlgEquiv.mul_apply]
    obtain ⟨ζ, hζ, hz⟩ := Subgroup.mem_map.mp (kummerRatio_mem_base hζ β hβ τ)
    have hτ : algebraMap K L (ζ : K) = τ (β : L) / (β : L) :=
      by
        have ht := congrArg (fun x : Lˣ ↦ (x : L)) hz
        simp only [Units.coe_map, kummerRatio_val] at ht
        exact ht
    have heq : τ (β : L) = algebraMap K L (ζ : K) * (β : L) :=
      (eq_div_iff β.ne_zero).mp hτ |>.symm
    rw [← hτ, heq, map_mul, σ.commutes]
    simp only [div_eq_mul_inv]
    ac_rfl

@[simp]
theorem kummerChar_apply {n : ℕ} [IsAbelianGalois K L]
    (hExp : ∀ σ : Gal(L/K), σ ^ n = 1) (hζ : (primitiveRoots n K).Nonempty) (β : Lˣ)
    (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) (σ : Gal(L/K)) :
    (kummerChar hExp hζ β hβ σ : Lˣ) = σ • β / β :=
  rfl

theorem kummerChar_apply_coe {n : ℕ} [IsAbelianGalois K L]
    (hExp : ∀ σ : Gal(L/K), σ ^ n = 1) (hζ : (primitiveRoots n K).Nonempty) (β : Lˣ)
    (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) (σ : Gal(L/K)) :
    ((kummerChar hExp hζ β hβ σ : Lˣ) : L) = σ (β : L) / (β : L) := by
  simp only [kummerChar_apply, kummerRatio_val]

theorem kummerChar_mem_rootsOfUnity_map {n : ℕ} [IsAbelianGalois K L]
    (hExp : ∀ σ : Gal(L/K), σ ^ n = 1) (hζ : (primitiveRoots n K).Nonempty) (β : Lˣ)
    (hβ : (β : L) ^ n ∈ Set.range (algebraMap K L)) (σ : Gal(L/K)) :
    (kummerChar hExp hζ β hβ σ : Lˣ)
      ∈ (rootsOfUnity n K).map (Units.map (algebraMap K L).toMonoidHom) :=
  kummerRatio_mem_base hζ β hβ σ
