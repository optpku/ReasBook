/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Recognize
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_CycloLevel
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Comparison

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
lemma identify_prime (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ¬ p.asIdeal ∣ m.finitePart)
    {n : ℕ} [NeZero n] {x : V} (hx : IsPrimitiveRoot x n)
    (ht : K⟮x⟯ ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (hn : (n : 𝓞 K) ∉ p.asIdeal)
    (hd : Module.finrank K L ∣ orderOf (p.asIdeal.absNorm : ZMod n))
    (ρ : Gal(W/K)) (hr : AlgEquiv.restrictNormalHom L (AlgEquiv.restrictNormalHom V ρ) =
      full K L (HeightOneSpectrum.primeIdealUnit K p))
    (he : AlgEquiv.restrictNormalHom V ρ x = x ^ p.asIdeal.absNorm) :
    identifies m L ρ ⟨_,prime_mem m p hp⟩ := by
  let δ := AlgEquiv.restrictNormalHom V ρ
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := of_not_not (fun h => hp (hm p h))
  obtain ⟨hv,hδ⟩ := recognize hx ht p hn hu δ hr he
  let F := fixedField (Subgroup.zpowers δ)
  letI : IsCyclotomicExtension {n} F V := diagonal_cyclo hx ht δ p.asIdeal.absNorm he hd
  let d : Modulus F := m.induce F ⊔ cyclotomicModulus n (NeZero.ne n)
  have hc : d.IsArtinMapFor V (full F V) := cyclo_level (m.induce F) n (NeZero.ne n)
  have hf : full K V (HeightOneSpectrum.primeIdealUnit K p) ∈ F.fixingSubgroup := by
    unfold F
    rw [hδ,fixingSubgroup_fixedField]
    exact Subgroup.mem_zpowers _
  obtain ⟨a,ha,ha'⟩ := above_prime p hv F hf d hc.1.1 (prime_free m (NeZero.ne n) p hp hn)
  exact identify m L ρ F d le_sup_left hc a _ ha (ha'.trans hδ)
end NumberField.NFReciprocity
