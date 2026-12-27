/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Prime
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Property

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

set_option maxHeartbeats 2000000 in
lemma down (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (hu : Algebra.IsUnramifiedIn (𝓞 V) p.asIdeal) :
    AlgEquiv.restrictNormalHom L (full K V (HeightOneSpectrum.primeIdealUnit K p)) =
      full K L (HeightOneSpectrum.primeIdealUnit K p) := by
  letI := p.isMaximal
  letI : p.asIdeal.LiesOver p.asIdeal := ⟨by ext; simp⟩
  have h : p.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    have h' := Ideal.cardQuot_pow_inertiaDeg p.asIdeal p.asIdeal
    have h1 : 1 < p.asIdeal.absNorm := by
      have h0 : 0 < p.asIdeal.absNorm :=
        Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot)
      have h2 : p.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
      omega
    apply Nat.pow_right_injective h1
    change p.asIdeal.absNorm ^ p.asIdeal.inertiaDeg (𝓞 K) = p.asIdeal.absNorm ^ 1
    rw [pow_one]
    exact h'
  have hh := transport_prime (K := K) (F := K) (L := L) (M := V) p p hp hu
  rw [h,pow_one] at hh
  exact hh

set_option maxHeartbeats 2000000 in
lemma above_prime (p : HeightOneSpectrum (𝓞 K)) (hu : Algebra.IsUnramifiedIn (𝓞 V) p.asIdeal)
    (F : IntermediateField K V)
    (he : full K V (HeightOneSpectrum.primeIdealUnit K p) ∈ F.fixingSubgroup)
    (n : Modulus F) (hn : ContainsRamifiedPrimes n V)
    (hfree : ∀ q : HeightOneSpectrum (𝓞 F), q.asIdeal.LiesOver p.asIdeal →
      ¬ q.asIdeal ∣ n.finitePart) :
    ∃ a : n.coprimeSubgroup, relNorm K F a.val = HeightOneSpectrum.primeIdealUnit K p ∧
      (full F V a.val).restrictScalars K = full K V (HeightOneSpectrum.primeIdealUnit K p) := by
  letI : Module.Finite (𝓞 K) (𝓞 F) := IsIntegralClosure.finite (𝓞 K) K F (𝓞 F)
  obtain ⟨⟨Q,hQ,hQp⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) p.asIdeal
  let q : HeightOneSpectrum (𝓞 F) := ⟨Q,hQ,Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨hQ,hQp⟩⟩
  letI : q.asIdeal.LiesOver p.asIdeal := hQp
  letI := p.isMaximal
  letI := q.isMaximal
  have hp := isUnramifiedIn_intermediateField_of_isUnramifiedIn F p hu
  have hq : Algebra.IsUnramifiedIn (𝓞 V) q.asIdeal :=
    of_not_not fun h => hfree q hQp (hn q h)
  have hs : full K F (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
    rw [← down p hp hu,← MonoidHom.mem_ker,IntermediateField.restrictNormalHom_ker]
    exact he
  have hf := split p hp hs q
  refine ⟨⟨_,prime_mem n q (hfree q hQp)⟩,?_,?_⟩
  · apply Units.ext
    change (relNorm K F (Units.mk0 (q.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
      (by simpa using q.ne_bot))).val = _
    rw [relNorm_coeIdeal K F q.asIdeal q.ne_bot,Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal
      p.asIdeal,hf,pow_one]
    rfl
  · have h := transport_prime (K := K) (F := F) (L := V) (M := V) p q hu hq
    rw [hf,pow_one] at h
    exact (show AlgEquiv.restrictNormalHom V
      ((full F V (HeightOneSpectrum.primeIdealUnit F q)).restrictScalars K) =
      (full F V (HeightOneSpectrum.primeIdealUnit F q)).restrictScalars K from by
        ext y
        exact ((full F V (HeightOneSpectrum.primeIdealUnit F q)).restrictScalars K).restrictNormal_commutes V y).symm.trans h
end NumberField.NFReciprocity
