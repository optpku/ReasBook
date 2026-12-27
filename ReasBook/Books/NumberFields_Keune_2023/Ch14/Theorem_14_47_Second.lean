/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_AtPrime

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V W : Type u} [Field V] [Field W] [NumberField V] [NumberField W]
  [Algebra K V] [Algebra K W] [Algebra V W] [IsScalarTower K V W]
  [FiniteDimensional K V] [FiniteDimensional K W] [IsAbelianGalois K V]
  [IsAbelianGalois K W] [Algebra L V] [IsScalarTower K L V] [FiniteDimensional L V]
  [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
lemma second (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ¬ p.asIdeal ∣ m.finitePart)
    {n : ℕ} [NeZero n] {x : W} (hx : IsPrimitiveRoot x n)
    (hb : K⟮x⟯ ⊓ (IsScalarTower.toAlgHom K V W).fieldRange = ⊥)
    (hn : (n : 𝓞 K) ∉ p.asIdeal)
    (hd : Module.finrank K V ∣ orderOf (p.asIdeal.absNorm : ZMod n))
    (ρ : Gal(W/K)) (hr : AlgEquiv.restrictNormalHom L (AlgEquiv.restrictNormalHom V ρ) =
      full K L (HeightOneSpectrum.primeIdealUnit K p))
    (he : ρ x = x ^ p.asIdeal.absNorm) :
    identifies m L ρ ⟨_,prime_mem m p hp⟩ := by
  letI : Algebra L W := ((algebraMap V W).comp (algebraMap L V)).toAlgebra
  letI : IsScalarTower L V W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K L W := IsScalarTower.of_algebraMap_eq fun z =>
    (IsScalarTower.algebraMap_apply K V W z).trans
      (congrArg (algebraMap V W) (IsScalarTower.algebraMap_apply K L V z))
  letI : FiniteDimensional L W := Module.Finite.of_restrictScalars_finite K L W
  let U := L⟮x⟯
  let y : U := ⟨x,mem_adjoin_simple_self L x⟩
  letI : FiniteDimensional K U := Module.Finite.trans L U
  letI : IsScalarTower K U W :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := U) (A := W) fun z => by
      rw [IsScalarTower.algebraMap_apply K L W,IsScalarTower.algebraMap_apply K L U,
        ← IsScalarTower.algebraMap_apply L U W]
  letI : IsAbelianGalois K U := IsAbelianGalois.tower_bot K U W
  have hy : IsPrimitiveRoot y n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hx
  have hl : (IsScalarTower.toAlgHom K L W).fieldRange ≤ (IsScalarTower.toAlgHom K V W).fieldRange := by
    rintro _ ⟨z,rfl⟩
    exact ⟨algebraMap L V z,rfl⟩
  have ht := inside K L x (eq_bot_iff.mpr ((inf_le_inf_left _ hl).trans hb.le))
  have hd' : Module.finrank K L ∣ Module.finrank K V :=
    ⟨Module.finrank L V,(Module.finrank_mul_finrank K L V).symm⟩
  apply identify_prime m hm p hp hy ht.1 hn (dvd_trans hd' hd) ρ
  · rw [← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply L U,
        IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply L V]
    exact hr
  · apply (algebraMap U W).injective
    rw [map_pow]
    exact (ρ.restrictNormal_commutes U y).trans he
end NumberField.NFReciprocity
