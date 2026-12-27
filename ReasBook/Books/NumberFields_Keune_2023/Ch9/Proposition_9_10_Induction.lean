/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10_Combine

@[expose] public noncomputable section
open scoped NumberField
open NumberField IntermediateField NFUnique
set_option backward.isDefEq.respectTransparency false
namespace NFPrimary
open scoped IsMulCommutative
set_option maxHeartbeats 1800000 in
lemma join_dvd
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p q : ℕ)
    (F E : IntermediateField ℚ L)
    [IsAbelianGalois ℚ F] [IsAbelianGalois ℚ E]
    (hF : Module.finrank ℚ F = p)
    (hE : Module.finrank ℚ E = q)
    (hs : F ⊔ E = ⊤) :
    IsAbelianGalois ℚ L ∧ Module.finrank ℚ L ∣ p*q := by
  classical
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
  have hcE : Nat.card Gal(E/ℚ) = q := by
    rw [IsGalois.card_aut_eq_finrank, hE]
  have hcL : Nat.card Gal(L/ℚ) = Module.finrank ℚ L :=
    IsGalois.card_aut_eq_finrank ℚ L
  have hd₂ : Module.finrank ℚ L ∣ p*q := by
    have hrange : Nat.card Gal(L/ℚ) = Nat.card ρ.range := by
      exact Nat.card_congr (Equiv.ofInjective ρ hinj)
    have hd : Nat.card ρ.range ∣ Nat.card (Gal(F/ℚ) × Gal(E/ℚ)) :=
      ρ.range.card_subgroup_dvd_card
    rw [← hrange, hcL, Nat.card_prod, hcF, hcE] at hd
    simpa only [pow_two] using hd
  exact ⟨hab,hd₂⟩

set_option maxHeartbeats 1800000 in
lemma prime_away (q : ℕ) [Fact q.Prime] : Away (CyclotomicField q ℚ) q := by
  let E := CyclotomicField q ℚ
  letI : IsCyclotomicExtension {q} ℚ E := CyclotomicField.isCyclotomicExtension _ _
  intro t ht hne
  have ht' := Nat.prime_iff_prime_int.mp ht
  apply (not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) ht').mp
  intro hd
  rw [IsCyclotomicExtension.Rat.discr_prime (p := q)] at hd
  rcases ht'.dvd_or_dvd hd with h|h
  · exact ht'.not_dvd_one (by simpa using ht'.dvd_of_dvd_pow h)
  · exact hne ((Nat.prime_dvd_prime_iff_eq ht (Fact.out : q.Prime)).mp
      (Int.natCast_dvd_natCast.mp (ht'.dvd_of_dvd_pow h)))

universe u
variable (p : ℕ) [Fact p.Prime]
set_option maxHeartbeats 1800000 in
lemma induction_step (q : ℕ) [Fact q.Prime] (hne : q ≠ p) (S : Finset ℕ)
    (ih : ∀ (F : Type u) [Field F] [NumberField F] [IsAbelianGalois ℚ F],
      (∃ n : ℕ, Module.finrank ℚ F = p ^ n) →
      (∀ t : ℕ, t.Prime → t ≠ p → t ∉ S →
        Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span ({(t:ℤ)} : Set ℤ))) → Inside F)
    (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (r : ℕ) (hk : Module.finrank ℚ K = p^r)
    (hu : ∀ t : ℕ, t.Prime → t ≠ p → t ∉ insert q S →
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span ({(t:ℤ)} : Set ℤ))) : Inside K := by
  have hq := (Fact.out : q.Prime)
  have hm : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
  let E := CyclotomicField q ℚ
  letI : IsCyclotomicExtension {q} ℚ E := CyclotomicField.isCyclotomicExtension _ _
  letI : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {q} ℚ E
  have hd : Module.finrank ℚ E = q-1 := by
    rw [IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat hq.pos),Nat.totient_prime hq]
  obtain ⟨L,fL,nL,gL,A,B,⟨a⟩,⟨b⟩,hs⟩ := joint K E
  letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom a.symm.toAlgHom
  letI : IsAbelianGalois ℚ B := IsAbelianGalois.of_algHom b.symm.toAlgHom
  have hb := b.toLinearEquiv.finrank_eq.symm.trans hd
  obtain ⟨ha,hl⟩ := join_dvd L _ _ A B (a.toLinearEquiv.finrank_eq.symm.trans hk) hb hs
  have hn : ¬q ∣ Module.finrank ℚ L := by
    intro h
    rcases hq.dvd_mul.mp (h.trans hl) with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd hm h; omega
  have hb' := away_hom B E b.symm.toAlgHom q (prime_away q)
  obtain ⟨F,hFB,hF,hur⟩ := drop L q B hb hb' hn
  letI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom F.val
  have hf : Module.finrank ℚ F ∣ p^r := by
    rw [← hF] at hl
    exact (Nat.mul_dvd_mul_iff_right hm).mp hl
  obtain ⟨n,_,hn'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hf
  have hfi : Inside F := by
    apply ih F ⟨n,hn'⟩
    intro t ht htp htS
    by_cases h : t = q
    · subst t; exact hur
    apply (unr_iff L F t ht).mpr
    intro P hP
    have hA : Algebra.IsUnramifiedIn (𝓞 A) (Ideal.span ({(t:ℤ)} : Set ℤ)) := by
      letI := a.symm.toAlgHom.toRingHom.toAlgebra
      have htz := Nat.prime_iff_prime_int.mp ht
      apply (not_dvd_discr_iff_isUnramifiedIn A (𝓞 A) htz).mp
      have hk' := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) htz).mpr
        (hu t ht htp (by simp [h,htS]))
      exact fun h => hk' (h.trans (discr_dvd_discr A K))
    have hbot : P.inertia Gal(L/ℚ) ≤ A.fixingSubgroup ⊓ B.fixingSubgroup :=
      le_inf ((unr_iff L A t ht).mp hA P hP) ((unr_iff L B t ht).mp (hb' t ht h) P hP)
    rw [← fixingSubgroup_sup,hs,fixingSubgroup_top] at hbot
    exact hbot.trans bot_le
  exact restrict_inside L K (A.val.comp a.toAlgHom)
    (combine L F B hFB hfi ⟨q,hq.pos,⟨b.symm.toAlgHom⟩⟩)
end NFPrimary
