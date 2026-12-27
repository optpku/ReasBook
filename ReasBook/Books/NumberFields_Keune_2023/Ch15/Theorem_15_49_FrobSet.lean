/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_44_Restriction
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.FrobeniusFiber

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal NFChange
variable [IsGalois K L]

def frobSet (σ : Gal(L/K)) : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
    ∃ q : Ideal (𝓞 L), q.IsMaximal ∧ q.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ q}

set_option maxHeartbeats 1800000 in
lemma congruence (p : Ideal (𝓞 K)) (q : Ideal (𝓞 L)) [hqp : q.LiesOver p]
    (σ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) σ q ↔ ∀ x : 𝓞 L, ∃ y : 𝓞 L,
        (y : L) = σ (x : L) ∧ y - x ^ Ideal.absNorm p ∈ q := by
  have hu : q.under (𝓞 K) = p := (q.over_def p).symm
  have hn : Ideal.absNorm p = Nat.card (𝓞 K ⧸ p) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change (∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ q.under (𝓞 K)) ∈ q) ↔ _
  rw [hu,← hn]
  constructor
  · exact fun hf x => ⟨σ • x,rfl,hf x⟩
  · intro hf x
    obtain ⟨y,hy,hm⟩ := hf x
    rw [← show y = σ • x from Subtype.ext hy]
    exact hm

lemma frobSet_eq (σ : Gal(L/K)) : frobSet σ =
    {p : Ideal (𝓞 K) | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
      ∃ q : Ideal (𝓞 L), q.IsMaximal ∧ q.LiesOver p ∧ (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧
        y - x ^ Ideal.absNorm p ∈ q)} := by
  ext p
  constructor
  · rintro ⟨hp,hu,q,hq,h,hσ⟩
    exact ⟨hp,hu,q,hq,h,(congruence p q σ).mp hσ⟩
  · rintro ⟨hp,hu,q,hq,h,hσ⟩
    exact ⟨hp,hu,q,hq,h,(congruence p q σ).mpr hσ⟩

set_option maxHeartbeats 1800000 in
lemma frob_unique [FiniteDimensional K L] {q : Ideal (𝓞 L)}
    [q.IsMaximal] [Algebra.IsUnramifiedAt (𝓞 K) q] {σ τ : Gal(L/K)}
    (hs : IsArithFrobAt (𝓞 K) σ q) (ht : IsArithFrobAt (𝓞 K) τ q) : σ = τ := by
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  letI : FaithfulSMul Gal(L/K) (𝓞 L) := IsGaloisGroup.faithful (𝓞 K)
  have hQ : q.primeCompl ≤ (𝓞 L)⁰ := by
    intro x hx
    change x ∉ q at hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hx (h.symm ▸ q.zero_mem)
  have hs' : (MulSemiringAction.toAlgEquiv (𝓞 K) (𝓞 L) σ).toAlgHom.IsArithFrobAt q := hs
  have ht' : (MulSemiringAction.toAlgEquiv (𝓞 K) (𝓞 L) τ).toAlgHom.IsArithFrobAt q := ht
  exact FaithfulSMul.eq_of_smul_eq_smul
    (fun x : 𝓞 L => DFunLike.congr_fun (hs'.eq_of_isUnramifiedAt ht' hQ) x)

set_option maxHeartbeats 1800000 in
lemma prime_frob [FiniteDimensional K L] [IsAbelianGalois K L] {p : Ideal (𝓞 K)} [hp : p.IsMaximal]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p) (q : Ideal (𝓞 L)) [hq : q.IsMaximal] [hqp : q.LiesOver p] :
    IsArithFrobAt (𝓞 K) (full K L (HeightOneSpectrum.primeIdealUnit K
      ⟨p,hp.isPrime,NeZero.ne p⟩)) q := by
  letI : Finite (𝓞 L ⧸ q) := Nat.finite_of_card_ne_zero (by
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using!
      (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne q)))
  let P : HeightOneSpectrum (𝓞 K) := ⟨p,hp.isPrime,NeZero.ne p⟩
  let Q : Ideal.primesOver P.asIdeal (𝓞 L) := ⟨q,hq.isPrime,hqp⟩
  rw [NFCyclo.prime P hu Q]
  exact IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) q

end NumberField.NFChebotarev
