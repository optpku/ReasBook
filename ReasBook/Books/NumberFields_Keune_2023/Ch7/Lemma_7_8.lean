/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_7
public import NumberFields_Keune_2023.Ch7.Remark_7_6

/-! # Lemma 7.5 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch7
variable {R S K L : Type*} [CommRing R] [ded : IsDedekindDomain R]
  [Field K] [Algebra R K] [frac : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [towerK : IsScalarTower R K L]
  [finiteKL : FiniteDimensional K L] [sepKL : Algebra.IsSeparable K L]
  [CommRing S] [Algebra R S] [Algebra S L] [towerS : IsScalarTower R S L]
  [integralS : IsIntegralClosure S R L]
include ded frac towerK finiteKL sepKL towerS integralS

theorem above_single_prime_eq_baseLocalization_mul
    (p : Ideal R) [hp : p.IsMaximal] :
    localizedImage R (L := L)
        (avoidMaximals (aboveMaximals (S := S) ({⟨p, hp⟩} : Set {p : Ideal R // p.IsMaximal}))) =
      Algebra.adjoin R ((algebraMap S L).range ∪
        Set.range (fun m : p.primeCompl => (algebraMap R L m)⁻¹)) := by
  classical
  letI : IsDomain S := by
    first
    | infer_instance
    | exact Function.Injective.isDomain (algebraMap S L)
        (IsIntegralClosure.algebraMap_injective S R L)
  have injRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have injRS : Function.Injective (algebraMap R S) := by
    intro x y h
    apply injRL
    simpa only [IsScalarTower.algebraMap_apply R S L] using
      congrArg (algebraMap S L) h
  letI : Module.IsTorsionFree R S := by
    first
    | infer_instance
    | exact (Module.isTorsionFree_iff_algebraMap_injective R S).mpr injRS
    | constructor
      intro r hr
      have hr0 : r ≠ 0 := by
        intro e
        exact zero_ne_one (α := R) (hr.1 (show r * 0 = r * 1 by simp [e]))
      have hrS : algebraMap R S r ≠ 0 := fun h =>
        hr0 (injRS (h.trans (map_zero _).symm))
      intro x y hxy
      apply mul_left_cancel₀ hrS
      simpa only [Algebra.smul_def] using hxy
  letI : IsFractionRing S L := by
    first
    | infer_instance
    | exact IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : IsDedekindDomain S := by
    first
    | infer_instance
    | exact IsIntegralClosure.isDedekindDomain R K L S
  letI : IsIntegrallyClosed S := by infer_instance
  have pc (q : Ideal S) [q.IsPrime] (x : S) :
      x ∈ q.primeCompl ↔ x ∉ q := Iff.rfl
  have over (q : Ideal S) :
      q.LiesOver p ↔ p = Ideal.comap (algebraMap R S) q := by
    constructor
    · rintro ⟨h⟩
      exact h
    · intro h
      exact ⟨h⟩
  unfold localizedImage
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨γ, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    have hav := γ.property
    simp only [avoidMaximals, aboveMaximals, Submonoid.mem_inf,
      Submonoid.mem_iInf, Subtype.forall, Set.mem_setOf_eq,
      Set.mem_singleton_iff, pc] at hav
    have havoid : ∀ q : Ideal S, q.IsMaximal → q.LiesOver p → (γ : S) ∉ q := by
      intro q hq hqp
      have hprime : q.IsPrime := hq.isPrime
      grind
    have hn : Algebra.intNorm R S (γ : S) ∉ p :=
      Ideal.norm_notMem_of_forall_notMem_primesOver (K := K) (L := L) p hp (γ : S) havoid
    have hd : (γ : S) ∣ algebraMap R S (Algebra.intNorm R S (γ : S)) := by
      apply Algebra.dvd_algebraMap_intNorm_self
    obtain ⟨b, hb⟩ := hd
    have hnL : algebraMap R L (Algebra.intNorm R S (γ : S)) ≠ 0 := by
      intro h
      have hz : Algebra.intNorm R S (γ : S) = 0 :=
        injRL (h.trans (map_zero _).symm)
      apply hn
      rw [hz]
      exact p.zero_mem
    have hprod : algebraMap R L (Algebra.intNorm R S (γ : S)) =
        algebraMap S L (γ : S) * algebraMap S L b := by
      rw [IsScalarTower.algebraMap_apply R S L, hb, map_mul]
    have hgL : algebraMap S L (γ : S) ≠ 0 := by
      intro h
      apply hnL
      rw [hprod, h, zero_mul]
    have hinv : (algebraMap S L (γ : S))⁻¹ =
        algebraMap S L b * (algebraMap R L (Algebra.intNorm R S (γ : S)))⁻¹ := by
      apply mul_left_cancel₀ hgL
      rw [mul_inv_cancel₀ hgL, ← mul_assoc, ← hprod, mul_inv_cancel₀ hnL]
    change (algebraMap S L (γ : S))⁻¹ ∈ Algebra.adjoin R _
    rw [hinv]
    refine mul_mem ?_ ?_
    · exact Algebra.subset_adjoin (Or.inl ⟨b, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨⟨Algebra.intNorm R S (γ : S), hn⟩, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨a, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    have ha : (a : R) ∉ p := a.property
    have ha0 : algebraMap R S (a : R) ≠ 0 := by
      intro h
      have hz : (a : R) = 0 := injRS (h.trans (map_zero _).symm)
      apply ha
      rw [hz]
      exact p.zero_mem
    have haQ : ∀ q : Ideal S, q.LiesOver p → algebraMap R S (a : R) ∉ q := by
      intro q hq hmem
      apply ha
      exact Eq.mpr (congrArg (fun J : Ideal R => (a : R) ∈ J) ((over q).mp hq)) hmem
    refine Algebra.subset_adjoin (Or.inr ⟨⟨algebraMap R S (a : R), ?_⟩, ?_⟩)
    · simp only [avoidMaximals, aboveMaximals, Submonoid.mem_inf,
        Submonoid.mem_iInf, Subtype.forall, Set.mem_setOf_eq,
        Set.mem_singleton_iff, mem_nonZeroDivisors_iff_ne_zero, pc]
      grind
    · exact congrArg Inv.inv (IsScalarTower.algebraMap_apply R S L (a : R)).symm

end NumberFieldText.Ch7
