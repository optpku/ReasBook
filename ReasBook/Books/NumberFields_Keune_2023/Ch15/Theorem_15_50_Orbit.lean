/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_49_FrobSet
public import Mathlib.GroupTheory.Rank

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal MulAction

lemma central {G : Type*} [Group G] (g : G) :
    Subgroup.zpowers g ≤ Subgroup.centralizer {g} :=
  Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)

lemma class_card {G : Type*} [Group G] (g : G) :
    {x : G | IsConj g x}.ncard * Nat.card (Subgroup.centralizer {g}) = Nat.card G := by
  have h : {x : G | IsConj g x} = orbit (ConjAct G) g := by
    ext
    simp only [Set.mem_setOf_eq,ConjAct.mem_orbit_conjAct,isConj_comm]
  rw [h,← Nat.card_coe_set_eq,Subgroup.nat_card_centralizer_nat_card_stabilizer,
    ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct G) g)

variable [IsGalois K L]

def aboveAt (σ : Gal(L/K)) (p : Ideal (𝓞 K)) : Set (Ideal (𝓞 L)) :=
  {q | q.IsMaximal ∧ q.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ q}

variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma decomp {p : Ideal (𝓞 K)} [p.IsMaximal] {q : Ideal (𝓞 L)} [q.IsMaximal] [hq : q.LiesOver p]
    {σ : Gal(L/K)} (hu : Algebra.IsUnramifiedIn (𝓞 L) p) (hs : IsArithFrobAt (𝓞 K) σ q) :
    Subgroup.zpowers σ = stabilizer Gal(L/K) q := by
  have he : q.under (𝓞 K) = p := (q.over_def p).symm
  letI : Finite (𝓞 K ⧸ p) := Nat.finite_of_card_ne_zero (by
    simpa only [Ideal.absNorm_apply,Submodule.cardQuot_apply] using! (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne p)))
  letI : Finite (𝓞 L ⧸ q) := Nat.finite_of_card_ne_zero (by
    simpa only [Ideal.absNorm_apply,Submodule.cardQuot_apply] using! (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne q)))
  letI : (q.under (𝓞 K)).IsMaximal := by rw [he]; infer_instance
  letI : Finite (𝓞 K ⧸ q.under (𝓞 K)) := by rw [he]; infer_instance
  letI : Algebra.IsUnramifiedAt (𝓞 K) q := hu q inferInstance hq
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  letI : FaithfulSMul Gal(L/K) (𝓞 L) := IsGaloisGroup.faithful (𝓞 K)
  exact CyclicCount.frob_generates (R := 𝓞 K) q σ hs

set_option maxHeartbeats 1800000 in
lemma above_orbit {p : Ideal (𝓞 K)} [p.IsMaximal] {q : Ideal (𝓞 L)} [q.IsMaximal] [q.LiesOver p]
    {σ : Gal(L/K)} (hu : Algebra.IsUnramifiedIn (𝓞 L) p) (hs : IsArithFrobAt (𝓞 K) σ q) :
    aboveAt σ p = orbit (Subgroup.centralizer {σ}) q := by
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  ext r
  constructor
  · rintro ⟨hr,hrp,ht⟩
    letI : Algebra.IsUnramifiedAt (𝓞 K) r := hu r hr.isPrime hrp
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p q r Gal(L/K)
    have h := hs.conj g
    rw [hg] at h
    exact ⟨⟨g,Subgroup.mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp (frob_unique h ht))⟩,hg⟩
  · rintro ⟨g,rfl⟩
    have ht := hs.conj g.val
    rw [mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp g.property)] at ht
    exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal (g.val • q) p,
      show (g.val • q).LiesOver p from inferInstance,ht⟩

set_option maxHeartbeats 1800000 in
lemma above_card {p : Ideal (𝓞 K)} {σ : Gal(L/K)} (h : p ∈ frobSet σ) :
    Nat.card (aboveAt σ p) * Nat.card (Subgroup.zpowers σ) =
      Nat.card (Subgroup.centralizer {σ}) := by
  obtain ⟨hp,hu,q,hq,hqp,hs⟩ := h
  let C := Subgroup.centralizer {σ}
  have he : Nat.card (stabilizer C q) = Nat.card (Subgroup.zpowers σ) := by
    have ht : stabilizer C q = (stabilizer Gal(L/K) q).subgroupOf C := rfl
    rw [ht,← decomp hu hs]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (central σ)).toEquiv
  rw [above_orbit hu hs,← he,← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup C q)

end NumberField.NFChebotarev
