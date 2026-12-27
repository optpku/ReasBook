/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import NumberFields_Keune_2023.Ch14.Assumption_14_9
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

theorem artin_norm_den_nonzero (a : (𝓞 L)⁰) :
    (Ideal.relNorm (𝓞 K) (Ideal.span {(a : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  rw [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff, Ideal.span_singleton_eq_bot]
  exact nonZeroDivisors.coe_ne_zero a

theorem artin_norm_div_eq {I : FractionalIdeal (𝓞 L)⁰ L} (a : (𝓞 L)⁰) (I₀ : Ideal (𝓞 L))
    (h : (Ideal.span {(a : 𝓞 L)} : FractionalIdeal (𝓞 L)⁰ L) * I = I₀) :
    (Ideal.relNorm (𝓞 K) I.num : FractionalIdeal (𝓞 K)⁰ K) /
      (Ideal.relNorm (𝓞 K) (Ideal.span {(I.den : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) =
    (Ideal.relNorm (𝓞 K) I₀ : FractionalIdeal (𝓞 K)⁰ K) /
      (Ideal.relNorm (𝓞 K) (Ideal.span {(a : 𝓞 L)}) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hden : (Ideal.span {(I.den : 𝓞 L)} : FractionalIdeal (𝓞 L)⁰ L) * I = I.num := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact I.den_mul_self_eq_num'
  have hm : Ideal.span {(a : 𝓞 L)} * I.num = Ideal.span {(I.den : 𝓞 L)} * I₀ := by
    apply FractionalIdeal.coeIdeal_injective (K := L)
    change ((Ideal.span {(a : 𝓞 L)} * I.num : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) =
      ((Ideal.span {(I.den : 𝓞 L)} * I₀ : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← hden, ← h]
    ac_rfl
  have e := congrArg (Ideal.relNorm (𝓞 K)) hm
  rw [map_mul, map_mul] at e
  apply (div_eq_div_iff (artin_norm_den_nonzero K L I.den) (artin_norm_den_nonzero K L a)).2
  have ee := congrArg (fun J : Ideal (𝓞 K) => (J : FractionalIdeal (𝓞 K)⁰ K)) e
  simpa only [FractionalIdeal.coeIdeal_mul, mul_comm] using ee

noncomputable def relativeIdealNorm :
    FractionalIdeal (𝓞 L)⁰ L →* FractionalIdeal (𝓞 K)⁰ K where
  toFun I :=
    (Ideal.relNorm (𝓞 K) I.num : FractionalIdeal (𝓞 K)⁰ K) *
      (((Ideal.relNorm (𝓞 K) (Ideal.span {(I.den : 𝓞 L)}) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K))⁻¹
  map_one' := by
    rw [← div_eq_mul_inv]
    rw [artin_norm_div_eq K L 1 ⊤ (by simp)]
    simp
  map_mul' I J := by
    simp only [← div_eq_mul_inv]
    rw [artin_norm_div_eq K L (I.den * J.den) (I.num * J.num) (by
      rw [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
      rw [← I.den_mul_self_eq_num', ← J.den_mul_self_eq_num',
        ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton]
      ac_rfl), Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul, map_mul,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, div_mul_div_comm]

/-- Unfolding of `relativeIdealNorm`: the relative norm of a fractional ideal `I` of `L` is
`N (num I) · (N (den I))⁻¹`, where `N` is the relative ideal norm `Ideal.relNorm (𝓞 K)`. -/
theorem relativeIdealNorm_apply (I : FractionalIdeal (𝓞 L)⁰ L) :
    relativeIdealNorm K L I =
      (Ideal.relNorm (𝓞 K) I.num : FractionalIdeal (𝓞 K)⁰ K) *
        (((Ideal.relNorm (𝓞 K) (Ideal.span {(I.den : 𝓞 L)}) : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K))⁻¹ := rfl

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

noncomputable def normIdealSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : Subgroup 𝔪.coprimeSubgroup :=
  (MonoidHom.range (Units.map (relativeIdealNorm K L))).subgroupOf 𝔪.coprimeSubgroup

/-- Membership in the norm-image subgroup `N_K^L(𝕀^𝔪(L))`: an element of `𝕀^𝔪(K)` lies in it
exactly when it is the relative norm of an invertible fractional ideal of `L`. -/
theorem mem_normIdealSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] {𝔞 : 𝔪.coprimeSubgroup} :
    𝔞 ∈ normIdealSubgroup 𝔪 L ↔ ∃ 𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ,
      Units.map (relativeIdealNorm K L) 𝔟 = (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := Iff.rfl

abbrev artinClassGroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Type u :=
  ↥𝔪.coprimeSubgroup ⧸
    (𝔪.normIdealSubgroup L ⊔ 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)

/-- The canonical projection `𝕀^𝔪(K) →* C_𝔪(L : K)` from the group of fractional ideals of `K`
relatively prime to `𝔪₀` onto the Artin class group `C_𝔪(L : K)`. -/
def artinClassGroup.mk (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : 𝔪.coprimeSubgroup →* 𝔪.artinClassGroup L :=
  QuotientGroup.mk' (𝔪.normIdealSubgroup L ⊔ 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)

/-- The projection `𝕀^𝔪(K) →* C_𝔪(L : K)` is surjective. -/
theorem artinClassGroup.mk_surjective (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] :
    Function.Surjective (artinClassGroup.mk 𝔪 L) := QuotientGroup.mk'_surjective _

theorem artinClassGroup.mk_eq_one_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (𝔞 : 𝔪.coprimeSubgroup) :
    artinClassGroup.mk 𝔪 L 𝔞 = 1 ↔
      𝔞 ∈ 𝔪.normIdealSubgroup L ⊔ 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup := QuotientGroup.eq_one_iff _

noncomputable def ramificationProduct (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : ℕ :=
  (Ideal.finite_factors (R := 𝓞 K) 𝔪.finitePart_ne_bot).toFinset.prod (fun p =>
      Ideal.ramificationIdxIn p.asIdeal (𝓞 L) * Ideal.inertiaDegIn p.asIdeal (𝓞 L)) *
    2 ^ Nat.card {v : InfinitePlace K // v ∈ 𝔪.infinitePart}

def IsRamificationModulus (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    Prop :=
  (∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      0 < 𝔪.finiteExponent 𝔭 ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) ∧
    ∀ v : InfinitePlace K, v ∈ 𝔪.infinitePart ↔ ¬ InfinitePlace.IsUnramifiedIn L v

/-- The defining characterization of `IsRamificationModulus`: the finite prime divisors of `𝔪₀`
are exactly the finite primes of `K` ramifying in `L`, and `𝔪_∞` consists exactly of the infinite
places of `K` ramifying in `L`. -/
theorem isRamificationModulus_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] :
    𝔪.IsRamificationModulus L ↔
      (∀ 𝔭 : HeightOneSpectrum (𝓞 K),
          0 < 𝔪.finiteExponent 𝔭 ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) ∧
        ∀ v : InfinitePlace K, v ∈ 𝔪.infinitePart ↔ ¬ InfinitePlace.IsUnramifiedIn L v := Iff.rfl

end Modulus

end NumberField
