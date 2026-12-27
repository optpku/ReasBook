/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_50_Orbit
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Ideal MulAction IntermediateField
variable [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    {σ : Gal(L/K)} (he : E.fixingSubgroup = Subgroup.zpowers σ)

include he in
lemma fixed_abelian : IsAbelianGalois E L := by
  letI : IsCyclic E.fixingSubgroup := he.symm ▸ inferInstanceAs (IsCyclic (Subgroup.zpowers σ))
  letI : IsCyclic Gal(L/E) :=
    isCyclic_of_surjective E.fixingSubgroupEquiv E.fixingSubgroupEquiv.surjective
  exact IsAbelianGalois.of_isCyclic E L

include he in
lemma fixed_order : finrank E L = Nat.card (Subgroup.zpowers σ) := by
  rw [← IsGalois.card_aut_eq_finrank,← he]
  exact Nat.card_congr E.fixingSubgroupEquiv.symm.toEquiv

set_option maxHeartbeats 1800000 in
lemma card_decomp {p : Ideal (𝓞 K)} [p.IsMaximal] {q : Ideal (𝓞 L)} [q.IsMaximal] [hq : q.LiesOver p]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p) :
    Nat.card (stabilizer Gal(L/K) q) = q.inertiaDeg (𝓞 K) := by
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  rw [Ideal.card_stabilizer_eq p q (G := Gal(L/K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx p q Gal(L/K),hu.ramificationIdx_eq_one hq,one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg p q Gal(L/K)]

lemma unramified {p : Ideal (𝓞 K)} [p.IsMaximal] (hu : Algebra.IsUnramifiedIn (𝓞 L) p)
    (r : Ideal (𝓞 E)) [r.IsMaximal] [r.LiesOver p] : Algebra.IsUnramifiedIn (𝓞 L) r := by
  intro q hq hqr
  letI : Algebra.IsUnramifiedAt (𝓞 K) q := hu q hq (Ideal.LiesOver.trans q r p)
  exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) q

include he in
lemma fixed_top {p : Ideal (𝓞 K)} [p.IsMaximal] {q : Ideal (𝓞 L)} [q.IsMaximal] [q.LiesOver p]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p) (hs : IsArithFrobAt (𝓞 K) σ q) :
    stabilizer Gal(L/E) q = ⊤ := by
  apply top_unique
  intro τ _
  obtain ⟨g,rfl⟩ := E.fixingSubgroupEquiv.surjective τ
  change (g.val : Gal(L/K)) ∈ stabilizer Gal(L/K) q
  rw [← decomp hu hs,← he]
  exact g.property

set_option maxHeartbeats 1800000 in
include he in
lemma fixed_norm {p : Ideal (𝓞 K)} [p.IsMaximal] {q : Ideal (𝓞 L)} [q.IsMaximal] [q.LiesOver p]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) p) (hs : IsArithFrobAt (𝓞 K) σ q)
    (r : Ideal (𝓞 E)) [r.IsMaximal] [r.LiesOver p] [q.LiesOver r] :
    Ideal.absNorm r = Ideal.absNorm p := by
  have h1 := card_decomp (q := q) hu
  rw [← decomp hu hs,← fixed_order E he] at h1
  have h2 := card_decomp (q := q) (unramified E hu r)
  rw [fixed_top E he hu hs,Nat.card_congr (Subgroup.topEquiv (G := Gal(L/E))).toEquiv,
    IsGalois.card_aut_eq_finrank] at h2
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) r q
  have hf : r.inertiaDeg (𝓞 K) = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R := E) (M := L))
    rw [one_mul]
    exact (congrArg (r.inertiaDeg (𝓞 K) * ·) h2).trans (ht.symm.trans h1.symm)
  have hn := Ideal.absNorm_pow_inertiaDeg p r
  rw [hf,pow_one] at hn
  exact hn.symm

end NumberField.NFChebotarev
