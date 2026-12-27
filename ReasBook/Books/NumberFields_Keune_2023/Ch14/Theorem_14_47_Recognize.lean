/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Auxiliary
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_LiftPrime

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [FiniteDimensional K V]
  [IsAbelianGalois K V] [Algebra L V] [IsScalarTower K L V] [IsAbelianGalois K L]
  [FiniteDimensional L V]

set_option maxHeartbeats 2000000 in
lemma recognize {n : ℕ} [NeZero n] {x : V} (hx : IsPrimitiveRoot x n)
    (ht : K⟮x⟯ ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (n : 𝓞 K) ∉ p.asIdeal)
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (δ : Gal(V/K)) (hr : AlgEquiv.restrictNormalHom L δ = full K L (HeightOneSpectrum.primeIdealUnit K p))
    (he : δ x = x ^ p.asIdeal.absNorm) :
    Algebra.IsUnramifiedIn (𝓞 V) p.asIdeal ∧ full K V (HeightOneSpectrum.primeIdealUnit K p) = δ := by
  let A := K⟮x⟯
  letI := hx.intermediateField_adjoin_isCyclotomicExtension K
  letI := IsCyclotomicExtension.isAbelianGalois {n} K A
  have ha : Algebra.IsUnramifiedIn (𝓞 A) p.asIdeal := NFCyclo.unramified (NeZero.ne n) p hp
  have hv := good_prime A ht p hu ha
  let γ := full K V (HeightOneSpectrum.primeIdealUnit K p)
  have hg : γ x = x ^ p.asIdeal.absNorm := root_action hx p hp γ (down p ha hv)
  refine ⟨hv,mul_inv_eq_one.mp (detect A ht (γ * δ⁻¹) ?_ ?_)⟩
  · rw [map_mul,map_inv,mul_inv_eq_one]
    have h : (AlgEquiv.restrictNormalHom A γ).toAlgHom =
        (AlgEquiv.restrictNormalHom A δ).toAlgHom := by
      apply adjoin_algHom_ext K
      intro y hy
      change y = x at hy
      subst y
      apply (algebraMap A V).injective
      let a : A := ⟨x,mem_adjoin_simple_self K x⟩
      exact (γ.restrictNormal_commutes A a).trans ((hg.trans he.symm).trans (δ.restrictNormal_commutes A a).symm)
    exact AlgEquiv.ext fun a => DFunLike.congr_fun h a
  · rw [map_mul,map_inv,mul_inv_eq_one,hr]
    exact down p hu hv
end NumberField.NFReciprocity
