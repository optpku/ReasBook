/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! # Proposition 7.80 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField Pointwise

universe u

namespace NumberField

theorem frobenius_isUnramifiedAt_of_isUnramified (K K' L M : Type u)
    [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L] [NumberField L]
    [Field M] [NumberField M]
    [Algebra K K'] [FiniteDimensional K K'] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L]
    [Algebra K' M] [FiniteDimensional K' M] [Algebra L M] [FiniteDimensional L M]
    [Algebra K M] [IsScalarTower K K' M] [IsScalarTower K L M]
    [SMulCommClass K K' M] [SMulCommClass K L M]
    [IsGalois K' M]
    (hM : (algebraMap K' M).fieldRange ⊔ (algebraMap L M).fieldRange = ⊤)
    (𝔮 : Ideal (𝓞 L)) [𝔮.IsPrime] [Finite (𝓞 L ⧸ 𝔮)]
    (h𝔮 : Algebra.IsUnramifiedAt (𝓞 K) 𝔮)
    (𝔮' : Ideal (𝓞 M)) [𝔮'.IsPrime] [Finite (𝓞 M ⧸ 𝔮')] [𝔮'.LiesOver 𝔮] :
    Algebra.IsUnramifiedAt (𝓞 K') 𝔮' := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 K') (𝓞 M) := IsIntegralClosure.finite (𝓞 K') K' M (𝓞 M)
  let p := 𝔮.under (𝓞 K)
  let r := 𝔮'.under (𝓞 K')
  letI : p.IsPrime := inferInstanceAs ((𝔮.under (𝓞 K)).IsPrime)
  letI : r.IsPrime := inferInstanceAs ((𝔮'.under (𝓞 K')).IsPrime)
  letI : 𝔮.LiesOver p := ⟨rfl⟩
  letI : 𝔮'.LiesOver r := ⟨rfl⟩
  have hq : 𝔮 ≠ ⊥ := by
    intro h; subst 𝔮
    letI : Infinite (𝓞 L) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 L)) Nat.cast_injective
    exact (Finite.of_equiv _ (RingEquiv.quotientBot (𝓞 L)).toEquiv : Finite (𝓞 L)).false
  have hq' : 𝔮' ≠ ⊥ := by
    intro h; subst 𝔮'
    letI : Infinite (𝓞 M) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 M)) Nat.cast_injective
    exact (Finite.of_equiv _ (RingEquiv.quotientBot (𝓞 M)).toEquiv : Finite (𝓞 M)).false
  letI : p.IsMaximal := (inferInstance : p.IsPrime).isMaximal (Ideal.under_ne_bot (𝓞 K) hq)
  letI : r.IsMaximal := (inferInstance : r.IsPrime).isMaximal (Ideal.under_ne_bot (𝓞 K') hq')
  have hp : Nat.card (𝔮.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p 𝔮).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p 𝔮 Gal(L/K)).trans
        (Ideal.ramificationIdx_eq_one_iff.mpr h𝔮))
  let res : Gal(M/K') →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  have hres (σ : Gal(M/K')) (x : L) : algebraMap L M (res σ x) = σ (algebraMap L M x) :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x
  have hinertia (σ : Gal(M/K')) (hσ : σ ∈ 𝔮'.inertia Gal(M/K')) : res σ = 1 := by
    have hmem : res σ ∈ 𝔮.inertia Gal(L/K) := by
      intro x
      rw [show 𝔮 = 𝔮'.under (𝓞 L) from (show 𝔮'.LiesOver 𝔮 from inferInstance).over]
      change algebraMap (𝓞 L) (𝓞 M) (res σ • x - x) ∈ 𝔮'
      have hc : algebraMap (𝓞 L) (𝓞 M) (res σ • x) = σ • algebraMap (𝓞 L) (𝓞 M) x := by
        apply RingOfIntegers.coe_injective
        exact hres σ (x : L)
      rw [map_sub, hc]
      exact hσ (algebraMap (𝓞 L) (𝓞 M) x)
    rwa [Subgroup.eq_bot_of_card_eq _ hp, Subgroup.mem_bot] at hmem
  have hinj (σ : Gal(M/K')) (hσ : res σ = 1) : σ = 1 := by
    let T := (σ.toRingHom).eqLocusField (RingHom.id M)
    have hF : (algebraMap K' M).fieldRange ≤ T := by
      intro z hz
      obtain ⟨x,rfl⟩ := hz
      exact σ.commutes x
    have hL : (algebraMap L M).fieldRange ≤ T := by
      intro z hz
      obtain ⟨x,rfl⟩ := hz
      have hh := hres σ x
      rw [hσ] at hh
      exact hh.symm
    have hT : T = ⊤ := top_unique (hM ▸ sup_le hF hL)
    ext z
    exact (show z ∈ T from hT.symm ▸ trivial)
  have he : 𝔮'.inertia Gal(M/K') = ⊥ := by
    apply le_antisymm _ bot_le
    intro σ hσ
    exact Subgroup.mem_bot.mpr (hinj σ (hinertia σ hσ))
  have hcard : Nat.card (𝔮'.inertia Gal(M/K')) = 1 := by rw [he]; simp
  have hram := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K')) r 𝔮'
  rw [hcard, Ideal.ramificationIdxIn_eq_ramificationIdx r 𝔮' Gal(M/K')] at hram
  exact Ideal.ramificationIdx_eq_one_iff.mp hram.symm

theorem frobenius_restrict_eq_pow_of_isUnramified (K K' L M : Type u)
    [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L] [NumberField L]
    [Field M] [NumberField M]
    [Algebra K K'] [FiniteDimensional K K'] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L]
    [Algebra K' M] [FiniteDimensional K' M] [Algebra L M] [FiniteDimensional L M]
    [Algebra K M] [IsScalarTower K K' M] [IsScalarTower K L M]
    [SMulCommClass K K' M] [SMulCommClass K L M]
    [IsGalois K' M]
    (hM : (algebraMap K' M).fieldRange ⊔ (algebraMap L M).fieldRange = ⊤)
    (𝔮 : Ideal (𝓞 L)) [𝔮.IsPrime] [Finite (𝓞 L ⧸ 𝔮)]
    (h𝔮 : Algebra.IsUnramifiedAt (𝓞 K) 𝔮)
    (𝔮' : Ideal (𝓞 M)) [𝔮'.IsPrime] [Finite (𝓞 M ⧸ 𝔮')] [𝔮'.LiesOver 𝔮] :
    AlgEquiv.restrictNormalHom L
        ((arithFrobAt (𝓞 K') (Gal(M/K') : Type u) 𝔮').restrictScalars K) =
      (arithFrobAt (𝓞 K) (Gal(L/K) : Type u) 𝔮) ^
        (𝔮'.under (𝓞 K')).inertiaDeg (𝓞 K) := by
  letI : Module.Finite (𝓞 K) (𝓞 K') := IsIntegralClosure.finite (𝓞 K) K K' (𝓞 K')
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 K') (𝓞 M) := IsIntegralClosure.finite (𝓞 K') K' M (𝓞 M)
  let p := 𝔮.under (𝓞 K)
  let r := 𝔮'.under (𝓞 K')
  letI : p.IsPrime := inferInstanceAs ((𝔮.under (𝓞 K)).IsPrime)
  letI : r.IsPrime := inferInstanceAs ((𝔮'.under (𝓞 K')).IsPrime)
  letI : 𝔮.LiesOver p := ⟨rfl⟩
  letI : 𝔮'.LiesOver r := ⟨rfl⟩
  have hq : 𝔮 ≠ ⊥ := by
    intro h; subst 𝔮
    letI : Infinite (𝓞 L) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 L)) Nat.cast_injective
    exact (Finite.of_equiv _ (RingEquiv.quotientBot (𝓞 L)).toEquiv : Finite (𝓞 L)).false
  have hq' : 𝔮' ≠ ⊥ := by
    intro h; subst 𝔮'
    letI : Infinite (𝓞 M) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 M)) Nat.cast_injective
    exact (Finite.of_equiv _ (RingEquiv.quotientBot (𝓞 M)).toEquiv : Finite (𝓞 M)).false
  letI : p.IsMaximal := (inferInstance : p.IsPrime).isMaximal (Ideal.under_ne_bot (𝓞 K) hq)
  letI : r.IsMaximal := (inferInstance : r.IsPrime).isMaximal (Ideal.under_ne_bot (𝓞 K') hq')
  letI : r.LiesOver p := ⟨by
    change 𝔮.under (𝓞 K) = (𝔮'.under (𝓞 K')).under (𝓞 K)
    rw [show 𝔮 = 𝔮'.under (𝓞 L) from (show 𝔮'.LiesOver 𝔮 from inferInstance).over,
      Ideal.under_under, Ideal.under_under]⟩
  let res : Gal(M/K') →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  have hres (σ : Gal(M/K')) (x : L) : algebraMap L M (res σ x) = σ (algebraMap L M x) :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x
  let σ := arithFrobAt (𝓞 K') Gal(M/K') 𝔮'
  let τ := arithFrobAt (𝓞 K) Gal(L/K) 𝔮
  change res σ = τ ^ r.inertiaDeg (𝓞 K)
  have hσ : IsArithFrobAt (𝓞 K') σ 𝔮' := IsArithFrobAt.arithFrobAt _ _ _
  have hτ : IsArithFrobAt (𝓞 K) τ 𝔮 := IsArithFrobAt.arithFrobAt _ _ _
  have hcard : Nat.card ((𝓞 K) ⧸ p) ^ r.inertiaDeg (𝓞 K) =
      Nat.card ((𝓞 K') ⧸ r) := Ideal.cardQuot_pow_inertiaDeg p r
  have hτpow (n : ℕ) (x : 𝓞 L) :
      Ideal.Quotient.mk 𝔮 ((τ ^ n) • x) =
        (Ideal.Quotient.mk 𝔮 x) ^ (Nat.card ((𝓞 K) ⧸ p) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk 𝔮 (τ • ((τ ^ n) • x)) = _
      have h := hτ.mk_apply ((τ ^ n) • x)
      change Ideal.Quotient.mk 𝔮 (τ • ((τ ^ n) • x)) =
        Ideal.Quotient.mk 𝔮 ((τ ^ n) • x) ^ Nat.card ((𝓞 K) ⧸ p) at h
      rw [h, ih, ← pow_mul, pow_succ]
  have hres' (x : 𝓞 L) : Ideal.Quotient.mk 𝔮 (res σ • x) =
      (Ideal.Quotient.mk 𝔮 x) ^ Nat.card ((𝓞 K') ⧸ r) := by
    rw [← map_pow, Ideal.Quotient.eq]
    rw [show 𝔮 = 𝔮'.under (𝓞 L) from (show 𝔮'.LiesOver 𝔮 from inferInstance).over]
    change algebraMap (𝓞 L) (𝓞 M) (res σ • x - x ^ Nat.card ((𝓞 K') ⧸ r)) ∈ 𝔮'
    have hc : algebraMap (𝓞 L) (𝓞 M) (res σ • x) = σ • algebraMap (𝓞 L) (𝓞 M) x := by
      apply RingOfIntegers.coe_injective
      exact hres σ (x : L)
    rw [map_sub, map_pow, hc]
    exact hσ (algebraMap (𝓞 L) (𝓞 M) x)
  let n := r.inertiaDeg (𝓞 K)
  have hn (x : 𝓞 L) : (res σ) • x - (τ ^ n) • x ∈ 𝔮 := by
    apply Ideal.Quotient.eq.mp
    rw [hres', hτpow, hcard]
  have hmem : res σ * (τ ^ n)⁻¹ ∈ 𝔮.inertia Gal(L/K) := by
    intro x
    simpa [mul_smul] using hn ((τ ^ n)⁻¹ • x)
  have hIn : Nat.card (𝔮.inertia Gal(L/K)) = 1 :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p 𝔮).trans
      ((Ideal.ramificationIdxIn_eq_ramificationIdx p 𝔮 Gal(L/K)).trans
        (Ideal.ramificationIdx_eq_one_iff.mpr h𝔮))
  rw [Subgroup.eq_bot_of_card_eq _ hIn, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

end NumberField
