/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Definition_7_109
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Filtration

/-! # Proposition 7.56 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x} [CommRing R]
  [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L] [MulSemiringAction Gal(L/K) S]

include instIsIntegralClosure

theorem normal_ramificationGroup (𝔮 : Ideal S) [𝔮.IsMaximal] (i : ℕ) :
    (ramificationGroup 𝔮 i : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮)).Normal := by
  constructor
  intro g hg h
  change ∀ α : S, (g : Gal(L/K)) • α - α ∈ 𝔮 ^ (i + 1) at hg
  change ∀ α : S, ((h : Gal(L/K)) * (g : Gal(L/K)) * (h : Gal(L/K))⁻¹) • α - α ∈ 𝔮 ^ (i + 1)
  intro x
  have hh : (h : Gal(L/K)) • 𝔮 = 𝔮 := h.property
  have hpow : (h : Gal(L/K)) • (𝔮 ^ (i + 1)) = 𝔮 ^ (i + 1) := by
    simp only [Ideal.pointwise_smul_def, Ideal.map_pow] at hh ⊢
    rw [hh]
  have hx := Ideal.smul_mem_pointwise_smul (h : Gal(L/K)) _ _ (hg ((h : Gal(L/K))⁻¹ • x))
  rw [hpow, smul_sub, ← mul_smul, smul_inv_smul] at hx
  simpa [mul_smul] using hx

theorem isSubnormal_ramificationGroup (𝔮 : Ideal S) [𝔮.IsMaximal] (i : ℕ) :
    (ramificationGroup 𝔮 i : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮)).IsSubnormal := by
  exact (normal_ramificationGroup (R := R) 𝔮 i).isSubnormal

theorem ramificationGroup_succ_le (𝔮 : Ideal S) (i : ℕ) :
    (ramificationGroup 𝔮 (i + 1) : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮)) ≤
      ramificationGroup 𝔮 i := by
  intro g hg x
  exact Ideal.pow_le_pow_right (Nat.le_succ (i + 1)) (hg x)

theorem normal_ramificationGroup_succ (𝔮 : Ideal S) [𝔮.IsMaximal] (i : ℕ) :
    ((ramificationGroup 𝔮 (i + 1) : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮)).subgroupOf
        (ramificationGroup 𝔮 i : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮))).Normal := by
  exact (normal_ramificationGroup (R := R) 𝔮 (i + 1)).subgroupOf _

theorem exists_ramificationGroup_eq_bot [SMulDistribClass Gal(L/K) S L]
    (𝔮 : Ideal S) [𝔮.IsMaximal] :
    ∃ i₀ : ℕ, ramificationGroup 𝔮 i₀ = (⊥ : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮)) := by
  classical
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L) (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have hmap (g : Gal(L/K)) (x : S) : algebraMap S L (g • x) = g (algebraMap S L x) := by
    simpa [Algebra.algebraMap_eq_smul_one] using (smul_distrib_smul g x (1 : L)).symm
  letI : FaithfulSMul Gal(L/K) S := ⟨by
    intro g h hgh
    apply AlgEquiv.ext
    intro z
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective S z
    rw [map_div₀ g, map_div₀ h, ← hmap g x, ← hmap g y, ← hmap h x, ← hmap h y, hgh x, hgh y]⟩
  let H := MulAction.stabilizer Gal(L/K) 𝔮
  letI := Fintype.ofFinite H
  have each : ∀ g : H, ∃ n, g ∈ ramificationGroup (K := K) (L := L) 𝔮 n → g = 1 := by
    intro g
    by_cases h : g = 1
    · exact ⟨0, fun _ => h⟩
    · have hnh : ¬ ∀ n, g ∈ ramificationGroup (K := K) (L := L) 𝔮 n := by
        intro hg
        apply h
        apply Subtype.ext
        apply eq_of_smul_eq_smul (α := S)
        intro a
        change (g : Gal(L/K)) • a = (1 : Gal(L/K)) • a
        rw [one_smul]
        apply sub_eq_zero.mp
        have hm : (g : Gal(L/K)) • a - a ∈ ⨅ n : ℕ, 𝔮 ^ n := by
          simp only [Submodule.mem_iInf]
          intro n
          cases n with
          | zero => simp
          | succ n => exact hg n a
        rw [Ideal.iInf_pow_eq_bot_of_isDomain 𝔮 Ideal.IsPrime.ne_top', Ideal.mem_bot] at hm
        exact hm
      obtain ⟨n, hn⟩ := not_forall.mp hnh
      exact ⟨n, fun hg => (hn hg).elim⟩
  choose n hn using each
  refine ⟨Finset.univ.sup n, le_antisymm (fun g hg => ?_) bot_le⟩
  apply Subgroup.mem_bot.mpr
  apply hn g
  have hlevel : n g ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ g)
  intro x
  exact Ideal.pow_le_pow_right (Nat.succ_le_succ hlevel) (hg x)

end Ideal
