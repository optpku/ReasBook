/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Lemma 7.4 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w x

open Ideal

namespace Ideal

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
  [IsIntegralClosure S R L] [Algebra.IsIntegral R S]
  [IsDedekindDomain S] [IsDomain S] [IsIntegrallyClosed S] [Module.Finite R S]
  [Module.IsTorsionFree R S] [IsFractionRing S L]

-- The standing setup of §7.1 (`R` Dedekind, `K = Frac R`, `L : K` finite separable, `S` the
-- integral closure of `R` in `L`), following `Ch7/Lemma_7_1.lean`. The additional hypotheses
-- `IsDomain S`, `IsIntegrallyClosed S`, `Module.IsTorsionFree R S`, `Algebra.IsIntegral R S`,

-- hypotheses.
private theorem exists_prime_over_of_relNorm_le
    (p : Ideal R) [hp : p.IsMaximal] (J : Ideal S) (hle : relNorm R J ≤ p) :
    ∃ Q : Ideal S, Q.IsMaximal ∧ Q.LiesOver p ∧ J ≤ Q := by
  classical
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    obtain ⟨Q,hQ,hQp⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := S) p
    exact ⟨Q,hQ,hQp,bot_le⟩
  | h₂ J hunit =>
    obtain rfl : J = ⊤ := by simpa using hunit
    exact (hp.ne_top (top_le_iff.mp (by simpa using hle))).elim
  | h₃ J Q hJ hQ ih =>
    rw [map_mul, hp.isPrime.mul_le] at hle
    haveI hmax : Q.IsMaximal := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
    rcases hle with hh | hh
    · let q := Q.comap (algebraMap R S)
      haveI : q.IsMaximal := isMaximal_comap_of_isIntegral_of_isMaximal Q
      haveI : Q.LiesOver q := ⟨rfl⟩
      obtain ⟨e,he⟩ := exists_relNorm_eq_pow_of_isPrime Q q
      have hqp : q ≤ p := fun x hx => hp.isPrime.mem_of_pow_mem e
        (hh (he.symm ▸ (Ideal.pow_mem_pow hx e)))
      have heq : q = p := (inferInstance : q.IsMaximal).eq_of_le hp.ne_top hqp
      exact ⟨Q,hmax,heq ▸ (inferInstance : Q.LiesOver q),Ideal.mul_le_right⟩
    · obtain ⟨Q',hm,hl,hsub⟩ := ih hh
      exact ⟨Q',hm,hl,Ideal.mul_le_left.trans hsub⟩

include R K L

theorem norm_notMem_of_forall_notMem_primesOver (𝔭 : Ideal R) (h𝔭 : 𝔭.IsMaximal) (γ : S)
    (h : ∀ (𝔮 : Ideal S), 𝔮.IsMaximal → 𝔮.LiesOver 𝔭 → γ ∉ 𝔮) :
    Algebra.intNorm R S γ ∉ 𝔭 := by
  intro hn
  have hle : relNorm R (span {γ}) ≤ 𝔭 := by rwa [relNorm_singleton, span_singleton_le_iff_mem]
  obtain ⟨Q,hQ,hl,hγ⟩ := exists_prime_over_of_relNorm_le 𝔭 (span {γ}) hle
  exact h Q hQ hl (hγ (mem_span_singleton_self _))

theorem norm_notMem_of_liesOver {𝔭 : Ideal R} (h𝔭 : 𝔭.IsMaximal) (γ : S)
    (h : ∀ (𝔮 : Ideal S) [𝔮.IsMaximal], 𝔮.LiesOver 𝔭 → γ ∉ 𝔮) :
    Algebra.intNorm R S γ ∉ 𝔭 := by
  exact norm_notMem_of_forall_notMem_primesOver (K := K) (L := L) 𝔭 h𝔭 γ
    (fun Q hm hl => @h Q hm hl)

theorem intNorm_mem_iff_exists_mem_primesOver (𝔭 : Ideal R) (h𝔭 : 𝔭.IsMaximal) (γ : S) :
    Algebra.intNorm R S γ ∈ 𝔭 ↔
      ∃ (𝔮 : Ideal S), 𝔮.IsMaximal ∧ 𝔮.LiesOver 𝔭 ∧ γ ∈ 𝔮 := by
  constructor
  · intro hγ
    by_contra! h
    exact norm_notMem_of_forall_notMem_primesOver (K := K) (L := L) 𝔭 h𝔭 γ h hγ
  · rintro ⟨Q,hQ,hl,hγ⟩
    rw [(liesOver_iff Q 𝔭).mp hl]
    apply relNorm_le_comap R Q
    rw [relNorm_apply]
    exact subset_span ⟨γ,hγ,rfl⟩

end Ideal
