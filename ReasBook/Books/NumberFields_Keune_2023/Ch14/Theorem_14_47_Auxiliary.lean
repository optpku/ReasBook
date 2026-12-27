/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Fixed
public import NumberFields_Keune_2023.Ch14.Proposition_14_44
public import NumberFields_Keune_2023.Ch14.Lemma_14_46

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

set_option maxHeartbeats 2000000 in
lemma root_action {n : ℕ} [NeZero n] {x : V} (hx : IsPrimitiveRoot x n)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (n : 𝓞 K) ∉ p.asIdeal)
    [IsAbelianGalois K K⟮x⟯] (δ : Gal(V/K))
    (he : AlgEquiv.restrictNormalHom K⟮x⟯ δ = full K K⟮x⟯ (HeightOneSpectrum.primeIdealUnit K p)) :
    δ x = x ^ p.asIdeal.absNorm := by
  let A := K⟮x⟯
  let y : A := ⟨x,mem_adjoin_simple_self K x⟩
  have hy : IsPrimitiveRoot y n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hx
  letI := hx.intermediateField_adjoin_isCyclotomicExtension K
  have h := NFCyclo.frob_power (NeZero.ne n) p hp hy.toInteger hy.toInteger_isPrimitiveRoot.pow_eq_one
  have h' : AlgEquiv.restrictNormalHom A δ y = y ^ p.asIdeal.absNorm := by
    rw [he]
    exact congrArg (fun a : 𝓞 A => (a : A)) h
  calc
    δ x = algebraMap A V ((AlgEquiv.restrictNormalHom A δ) y) := (δ.restrictNormal_commutes A y).symm
    _ = x ^ p.asIdeal.absNorm := by rw [h',map_pow]; rfl

set_option maxHeartbeats 2000000 in
lemma with_aux [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    {P : Prop} (f : ∀ (V : Type u) [Field V] [NumberField V] [Algebra K V] [Algebra L V]
      [IsScalarTower K L V] [FiniteDimensional K V] [FiniteDimensional L V] [IsAbelianGalois K V]
      (n : ℕ) [NeZero n] (x : V) (δ : Gal(V/K)), IsPrimitiveRoot x n →
      (n : 𝓞 K) ∉ p.asIdeal → Module.finrank K L ∣ orderOf (p.asIdeal.absNorm : ZMod n) →
      K⟮x⟯ ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤ →
      K⟮x⟯ ⊓ (IsScalarTower.toAlgHom K L V).fieldRange = ⊥ →
      AlgEquiv.restrictNormalHom L δ = σ → δ x = x ^ p.asIdeal.absNorm → P) : P := by
  obtain ⟨l,hl,_,a,z,_,hz,hp,hd,hb⟩ :=
    (infinite_auxiliary_cyclotomic_primePowers (L := L) p).nonempty
  let n := l ^ a
  letI : NeZero n := ⟨pow_ne_zero a hl.ne_zero⟩
  let V := L⟮z⟯
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := L) z)
  letI : FiniteDimensional K V := Module.Finite.trans L V
  letI : NumberField V := NumberField.of_module_finite L V
  let x : V := ⟨z,mem_adjoin_simple_self L z⟩
  have hx : IsPrimitiveRoot x n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have hu : (n : 𝓞 K) ∉ p.asIdeal := by
    intro he
    exact hp (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (by simpa [n] using he)))
  have ht := inside K L z hb
  letI := hx.intermediateField_adjoin_isCyclotomicExtension K
  letI := IsCyclotomicExtension.isAbelianGalois {n} K K⟮x⟯
  letI := composite K⟮x⟯ ht.1
  obtain ⟨δ,hδ,he⟩ := combine K⟮x⟯ ht.1 ht.2 σ (full K K⟮x⟯ (HeightOneSpectrum.primeIdealUnit K p))
  exact f V n x δ hx hu hd ht.1 ht.2 hδ (root_action hx p hu δ he)
end NumberField.NFReciprocity
