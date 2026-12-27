/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Nakayama
public import NumberFields_Keune_2023.Ch9.Lemma_9_2
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section
open scoped NumberField

set_option backward.isDefEq.respectTransparency false
namespace NFUnique

open scoped NumberField
open IntermediateField IsGalois

set_option maxHeartbeats 1500000 in
set_option backward.defeqAttrib.useBackward true in
lemma cyclo_deg (p : ℕ) [Fact p.Prime] [NeZero p] (ho : Odd p) :
    ∃ E : IntermediateField ℚ (CyclotomicField (p ^ 2) ℚ),
      Module.finrank ℚ E = p ∧
      IsAbelianGalois ℚ E ∧
      (∀ q : ℕ, q.Prime → q ≠ p →
        Algebra.IsUnramifiedIn (𝓞 E)
          (Ideal.span ({(q : ℤ)} : Set ℤ))) := by
  let L := CyclotomicField (p ^ 2) ℚ
  letI : IsCyclotomicExtension {p ^ 2} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {p^2} ℚ L
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hpm : 0 < p - 1 := by
    have := hp.two_le
    omega
  have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    simp
  have hirr : Irreducible (Polynomial.cyclotomic (p ^ 2) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p ^ 2))
  let e : (L ≃ₐ[ℚ] L) ≃* (ZMod (p ^ 2))ˣ := by
    apply IsCyclotomicExtension.autEquivPow
    exact hirr
  letI : IsCyclic (ZMod (p ^ 2))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp2 2
  have hcard : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, htot]
  obtain ⟨τ, hτ⟩ :=
    (isCyclic_iff_exists_orderOf_eq_natCard
      (α := (ZMod (p ^ 2))ˣ)).mp inferInstance
  let σ : L ≃ₐ[ℚ] L := e.symm τ
  have hσ : orderOf σ = p * (p - 1) := by
    change orderOf (e.symm τ) = p * (p - 1)
    rw [e.symm.orderOf_eq, hτ, hcard]
  let H : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (σ ^ p)
  have hH : Nat.card H = p - 1 := by
    change Nat.card (Subgroup.zpowers (σ ^ p)) = p - 1
    rw [Nat.card_zpowers, orderOf_pow' (x := σ) hp.ne_zero, hσ]
    rw [Nat.gcd_eq_right (dvd_mul_right p (p - 1))]
    exact Nat.mul_div_cancel_left (p - 1) hp.pos
  let E : IntermediateField ℚ L := fixedField H
  have hEL : Module.finrank E L = p - 1 := by
    change Module.finrank (fixedField H) L = p - 1
    rw [finrank_fixedField_eq_card, hH]
  have hL : Module.finrank ℚ L = p * (p - 1) := by
    rw [← htot]
    apply IsCyclotomicExtension.finrank
    exact hirr
  have hE : Module.finrank ℚ E = p := by
    apply Nat.eq_of_mul_eq_mul_right hpm
    calc
      Module.finrank ℚ E * (p - 1) =
          Module.finrank ℚ E * Module.finrank E L := by rw [hEL]
      _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ E L
      _ = p * (p - 1) := hL
  refine ⟨E, hE, ?_, ?_⟩
  · exact IsAbelianGalois.of_algHom E.val
  · intro q hq hqp
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) hqz).mp
    intro hd
    have hdL : (q : ℤ) ∣ NumberField.discr L :=
      dvd_trans hd (NumberField.discr_dvd_discr E L)
    have hdiscr : NumberField.discr L =
        (-1 : ℤ) ^ (Nat.totient (p ^ 2) / 2) *
          (p : ℤ) ^ (p ^ (2 - 1) * ((p - 1) * 2 - 1)) := by
      apply IsCyclotomicExtension.Rat.discr_prime_pow (p := p) (k := 2)
    rw [hdiscr] at hdL
    rcases hqz.dvd_or_dvd hdL with hs | hpow
    · have hs' : (q : ℤ) ∣ -1 := hqz.dvd_of_dvd_pow hs
      exact hqz.not_dvd_one (by simpa using hs')
    · have hdiv : (q : ℤ) ∣ (p : ℤ) := hqz.dvd_of_dvd_pow hpow
      have hdiv' : q ∣ p := Int.natCast_dvd_natCast.mp hdiv
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv')

end NFUnique

namespace NFUnique

open IntermediateField
open scoped IsMulCommutative

private lemma intermediate_eq_top_of_finrank_eq
    (L : Type*) [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (p : ℕ) (hp : 0 < p)
    (hF : Module.finrank ℚ F = p)
    (hL : Module.finrank ℚ L = p) : F = ⊤ := by
  have ht := Module.finrank_mul_finrank ℚ F L
  rw [hF, hL] at ht
  rw [← IntermediateField.finrank_eq_one_iff_eq_top]
  apply Nat.mul_left_cancel hp
  simpa using ht

private lemma prime_sq_of_dvd
    (p n : ℕ) (hp : p.Prime)
    (h₁ : p ∣ n) (h₂ : n ∣ p ^ 2) (hne : n ≠ p) :
    n = p ^ 2 := by
  obtain ⟨k, hk⟩ := h₁
  rw [hk, pow_two] at h₂
  have hkp : k ∣ p := Nat.dvd_of_mul_dvd_mul_left hp.pos h₂
  rcases (Nat.dvd_prime hp).mp hkp with hk₁ | hkp'
  · exact (hne (by simpa [hk₁] using hk)).elim
  · rw [hk, hkp', pow_two]

set_option maxHeartbeats 1500000 in
private lemma not_cyclic_of_prime_sq_exponent
    (G : Type*) [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime)
    (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ g : G, g ^ p = 1) : ¬ IsCyclic G := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have htop : Subgroup.zpowers g = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact hg x
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top]
  have hd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hexp g)
  rw [hord, hcard] at hd
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hd
  have hlt : p < p ^ 2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  exact (not_lt_of_ge hle) hlt

set_option maxHeartbeats 1500000 in
lemma comp_top
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (F E : IntermediateField ℚ L)
    [IsAbelianGalois ℚ F] [IsAbelianGalois ℚ E]
    (hF : Module.finrank ℚ F = p)
    (hE : Module.finrank ℚ E = p)
    (hs : F ⊔ E = ⊤) (hne : F ≠ E) :
    IsAbelianGalois ℚ L ∧ Module.finrank ℚ L = p ^ 2 ∧
      ¬ IsCyclic Gal(L/ℚ) := by
  classical
  have hp : p.Prime := Fact.out
  let rF : Gal(L/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  let rE : Gal(L/ℚ) →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  let ρ : Gal(L/ℚ) →* Gal(F/ℚ) × Gal(E/ℚ) := rF.prod rE
  have hkF : rF.ker = F.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker F
  have hkE : rE.ker = E.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker E
  have hker : ρ.ker = ⊥ := by
    calc
      ρ.ker = rF.ker ⊓ rE.ker := by
        ext σ
        simp only [MonoidHom.mem_ker, Subgroup.mem_inf]
        change (rF σ, rE σ) = (1, 1) ↔ rF σ = 1 ∧ rE σ = 1
        exact Prod.mk.injEq _ _ _ _ |>.to_iff
      _ = F.fixingSubgroup ⊓ E.fixingSubgroup := by rw [hkF, hkE]
      _ = (F ⊔ E).fixingSubgroup := by
        rw [IntermediateField.fixingSubgroup_sup]
      _ = ⊥ := by rw [hs, IntermediateField.fixingSubgroup_top]
  have hinj : Function.Injective ρ :=
    ρ.ker_eq_bot_iff.mp hker
  have hcomm : IsMulCommutative Gal(L/ℚ) := by
    constructor
    constructor
    intro σ τ
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  have hab : IsAbelianGalois ℚ L :=
    { toIsGalois := inferInstance
      toIsMulCommutative := hcomm }
  have hcF : Nat.card Gal(F/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hF]
  have hcE : Nat.card Gal(E/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hE]
  have hcL : Nat.card Gal(L/ℚ) = Module.finrank ℚ L :=
    IsGalois.card_aut_eq_finrank ℚ L
  have hd₂ : Module.finrank ℚ L ∣ p ^ 2 := by
    have hrange : Nat.card Gal(L/ℚ) = Nat.card ρ.range := by
      exact Nat.card_congr (Equiv.ofInjective ρ hinj)
    have hd : Nat.card ρ.range ∣ Nat.card (Gal(F/ℚ) × Gal(E/ℚ)) :=
      ρ.range.card_subgroup_dvd_card
    rw [← hrange, hcL, Nat.card_prod, hcF, hcE] at hd
    simpa only [pow_two] using hd
  have hd₁ : p ∣ Module.finrank ℚ L := by
    refine ⟨Module.finrank F L, ?_⟩
    rw [← hF]
    exact (Module.finrank_mul_finrank ℚ F L).symm
  have hnp : Module.finrank ℚ L ≠ p := by
    intro hL
    have htF : F = ⊤ :=
      intermediate_eq_top_of_finrank_eq L F p hp.pos hF hL
    have htE : E = ⊤ :=
      intermediate_eq_top_of_finrank_eq L E p hp.pos hE hL
    exact hne (htF.trans htE.symm)
  have hdegree : Module.finrank ℚ L = p ^ 2 :=
    prime_sq_of_dvd p (Module.finrank ℚ L) hp hd₁ hd₂ hnp
  have hexp : ∀ σ : Gal(L/ℚ), σ ^ p = 1 := by
    intro σ
    apply hinj
    rw [map_pow, map_one]
    have hpowF : (rF σ) ^ p = 1 := by
      rw [← hcF]
      exact pow_card_eq_one'
    have hpowE : (rE σ) ^ p = 1 := by
      rw [← hcE]
      exact pow_card_eq_one'
    change (rF σ, rE σ) ^ p = (1, 1)
    apply Prod.ext
    · simpa using hpowF
    · simpa using hpowE
  have hnc : ¬ IsCyclic Gal(L/ℚ) :=
    not_cyclic_of_prime_sq_exponent (Gal(L/ℚ)) p hp
      (hcL.trans hdegree) hexp
  exact ⟨hab, hdegree, hnc⟩

end NFUnique

universe u

namespace NFUnique

set_option maxHeartbeats 1500000 in
lemma joint (K : Type u) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (E : Type) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A B : IntermediateField ℚ L),
      Nonempty (K ≃ₐ[ℚ] A) ∧ Nonempty (E ≃ₐ[ℚ] B) ∧ A ⊔ B = ⊤ := by
  let f : K →ₐ[ℚ] AlgebraicClosure K :=
    IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  let g : E →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  let S : IntermediateField ℚ (AlgebraicClosure K) := f.fieldRange
  let T : IntermediateField ℚ (AlgebraicClosure K) := g.fieldRange
  let eS : K ≃ₐ[ℚ] S := f.equivFieldRange
  let eT : E ≃ₐ[ℚ] T := g.equivFieldRange
  letI : IsAbelianGalois ℚ S :=
    IsAbelianGalois.of_algHom eS.symm.toAlgHom
  letI : IsAbelianGalois ℚ T :=
    IsAbelianGalois.of_algHom eT.symm.toAlgHom
  letI : FiniteDimensional ℚ S :=
    FiniteDimensional.of_injective eS.symm.toLinearMap eS.symm.injective
  letI : FiniteDimensional ℚ T :=
    FiniteDimensional.of_injective eT.symm.toLinearMap eT.symm.injective
  let L : IntermediateField ℚ (AlgebraicClosure K) := S ⊔ T
  letI : Normal ℚ L := by
    change Normal ℚ ↥(S ⊔ T)
    exact IntermediateField.normal_sup (F := ℚ) (K := AlgebraicClosure K) S T
  letI : FiniteDimensional ℚ L := by
    change FiniteDimensional ℚ ↥(S ⊔ T)
    infer_instance
  letI : NumberField L := by
    constructor
  letI : IsGalois ℚ L := by
    constructor
  have hS : S ≤ L := le_sup_left
  have hT : T ≤ L := le_sup_right
  let A : IntermediateField ℚ L := IntermediateField.restrict hS
  let B : IntermediateField ℚ L := IntermediateField.restrict hT
  refine ⟨↥L, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_, ?_⟩
  · exact ⟨eS.trans (IntermediateField.restrict_algEquiv hS)⟩
  · exact ⟨eT.trans (IntermediateField.restrict_algEquiv hT)⟩
  · apply IntermediateField.lift_injective L
    exact (IntermediateField.lift_sup ℚ L A B).trans
      ((congrArg₂ (fun R W : IntermediateField ℚ (AlgebraicClosure K) => R ⊔ W)
        (IntermediateField.lift_restrict hS) (IntermediateField.lift_restrict hT)).trans
        (IntermediateField.lift_top ℚ L).symm)

end NFUnique
