/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_IdealsAvoiding
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public noncomputable section
open scoped Pointwise nonZeroDivisors NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
universe u
namespace FractionalIdeal.NFSup
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [CommGroup G] [Fintype G] {X : Type} [CommGroup X] [MulDistribMulAction G X]

lemma norm_prod (x : X) :
    (Rep.ofMulDistribMulAction G X).norm.hom (Additive.ofMul x) =
      Additive.ofMul (∏ g : G,g • x) := by
  rw [Rep.norm_apply,Representation.norm,LinearMap.sum_apply,ofMul_prod]
  rfl

set_option maxHeartbeats 1300000 in
lemma delta_pow (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (x : X) (hx : ∏ g : G,g • x = 1) :
    ∃ t : X, σ • t = t * x ^ Fintype.card G := by
  classical
  let δ : X →* X :=
    { toFun := fun t => σ • t / t
      map_one' := by simp
      map_mul' := by intro a b; rw [smul_mul',div_mul_div_comm] }
  let H : Subgroup G :=
    { carrier := {g | ∀ a : X, g • a / a ∈ δ.range}
      one_mem' := by intro a; simp
      mul_mem' := by
        intro g h hg hh a
        rw [mul_smul,← div_mul_div_cancel (g • h • a) (h • a) a]
        exact δ.range.mul_mem (hg _) (hh _)
      inv_mem' := by
        intro g hg a
        have hh := δ.range.inv_mem (hg (g⁻¹ • a))
        rwa [smul_inv_smul,inv_div] at hh }
  have hle : Subgroup.zpowers σ ≤ H := (Subgroup.zpowers_le.mpr (fun a => ⟨a,rfl⟩))
  have h : (∏ g : G, g • x / x) ∈ δ.range :=
    δ.range.prod_mem fun g _ => hle (hσ g) x
  rw [Finset.prod_div_distrib,hx,Finset.prod_const,Finset.card_univ,one_div] at h
  obtain ⟨t,ht⟩ := δ.range.inv_mem h
  rw [inv_inv] at ht
  exact ⟨t,(div_eq_iff_eq_mul.mp (show σ • t / t = _ from ht)).trans (mul_comm _ _)⟩

end FractionalIdeal.NFSup
