/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_7
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NFComplex
open NumberField IntermediateField NFUnique NFReal
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma cyclo_pow (r : ℕ) (hr : 0 < r) (E : Type*) [Field E] [NumberField E]
    [IsCyclotomicExtension {2^(r+2)} ℚ E] (σ : Gal(E/ℚ)) :
    σ ^ (2^r) = 1 := by
  let e := IsCyclotomicExtension.autEquivPow E (Polynomial.cyclotomic.irreducible_rat
    (NeZero.pos (2^(r+2))))
  apply e.injective
  rw [map_pow,map_one]
  have h := ArithmeticFunction.carmichael_two_pow_of_ne_two (n := r+2) (by omega)
  rw [ArithmeticFunction.carmichael_eq_exponent', Nat.add_sub_cancel] at h
  exact h ▸ Monoid.pow_exponent_eq_one (e σ)

open scoped IsMulCommutative
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma comp_bound
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ)
    (F E : IntermediateField ℚ L)
    [IsAbelianGalois ℚ F] [IsAbelianGalois ℚ E]
    (hF : Module.finrank ℚ F = p)
    (hE : Module.finrank ℚ E = p * 2)
    (he : ∀ σ : Gal(E/ℚ), σ ^ p = 1)
    (hs : F ⊔ E = ⊤) :
    IsAbelianGalois ℚ L ∧ Nat.card Gal(L/ℚ) ∣ p*(p*2) ∧
    (∀ σ : Gal(L/ℚ), σ ^ p = 1) := by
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
  have hcE : Nat.card Gal(E/ℚ) = p*2 := by
    rw [IsGalois.card_aut_eq_finrank, hE]
  have hcL : Nat.card Gal(L/ℚ) = Module.finrank ℚ L :=
    IsGalois.card_aut_eq_finrank ℚ L
  have hd₂ : Module.finrank ℚ L ∣ p*(p*2) := by
    have hrange : Nat.card Gal(L/ℚ) = Nat.card ρ.range := by
      exact Nat.card_congr (Equiv.ofInjective ρ hinj)
    have hd : Nat.card ρ.range ∣ Nat.card (Gal(F/ℚ) × Gal(E/ℚ)) :=
      ρ.range.card_subgroup_dvd_card
    rw [← hrange, hcL, Nat.card_prod, hcF, hcE] at hd
    simpa only [pow_two] using hd
  have hexp : ∀ σ : Gal(L/ℚ), σ ^ p = 1 := by
    intro σ
    apply hinj
    rw [map_pow, map_one]
    have hpowF : (rF σ) ^ p = 1 := by
      rw [← hcF]
      exact pow_card_eq_one'
    have hpowE : (rE σ) ^ p = 1 := by
      exact he _
    change (rF σ, rE σ) ^ p = (1, 1)
    apply Prod.ext
    · simpa using hpowF
    · simpa using hpowE
  exact ⟨hab, by rw [hcL]; exact hd₂, hexp⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma degree_bound (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    [IsTotallyComplex L] (r : ℕ) (hu : Away L 2)
    (hc : Nat.card Gal(L/ℚ) ∣ 2 ^ r * (2 ^ r * 2)) (he : ∀ σ : Gal(L/ℚ), σ ^ (2 ^ r) = 1) :
    Module.finrank ℚ L ∣ 2^r * 2 := by
  let R := maximalRealSubfield L
  letI : IsAbelianGalois ℚ R := IsAbelianGalois.tower_bot ℚ R L
  have hr : Away R 2 := away_hom R L (IsScalarTower.toAlgHom ℚ R L) 2 hu
  have hd := Module.finrank_mul_finrank ℚ R L
  rw [Algebra.IsQuadraticExtension.finrank_eq_two R L] at hd
  have hk : Nat.card Gal(R/ℚ) ∣ 2^(r+(r+1)) := by
    rw [IsGalois.card_aut_eq_finrank, pow_add, pow_succ]
    rw [IsGalois.card_aut_eq_finrank, ← hd] at hc
    exact dvd_trans (dvd_mul_right _ _) hc
  have hcy := cyclic_unique Gal(R/ℚ) _ hk (unique_index R hr)
  obtain ⟨σ,hσ⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Gal(R/ℚ))).mp hcy
  obtain ⟨τ,hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := R) (E := L) σ
  rw [← hd, ← IsGalois.card_aut_eq_finrank, ← hσ]
  apply Nat.mul_dvd_mul_right
  apply orderOf_dvd_of_pow_eq_one
  rw [← hτ, ← map_pow, he, map_one]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma cyclo_away (d : ℕ) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {2^(d+1)} ℚ L] : Away L 2 := by
  intro q hq hne
  have hqz := Nat.prime_iff_prime_int.mp hq
  apply (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hqz).mp
  intro hd
  rw [IsCyclotomicExtension.Rat.discr_prime_pow (p := 2) (k := d+1)] at hd
  rcases hqz.dvd_or_dvd hd with h1|h2
  · exact hqz.not_dvd_one (by simpa using hqz.dvd_of_dvd_pow h1)
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp (hqz.dvd_of_dvd_pow h2)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma cyclo_deg (d : ℕ) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {2^(d+1)} ℚ L] : Module.finrank ℚ L = 2^d := by
  rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat
    (NeZero.pos (2^(d+1)))), Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma embed_cyclo (r : ℕ) (hr : 0 < r) (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] [IsAbelianGalois ℚ K] (hk : Module.finrank ℚ K = 2 ^ r)
    (hu : Away K 2) : Nonempty (K →ₐ[ℚ] CyclotomicField (2^(r+2)) ℚ) := by
  let E := CyclotomicField (2^(r+2)) ℚ
  letI : IsCyclotomicExtension {2^(r+2)} ℚ E := CyclotomicField.isCyclotomicExtension _ _
  letI : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {2^(r+2)} ℚ E
  obtain ⟨L, fL, nL, gL, A, B, ⟨a⟩, ⟨b⟩, hs⟩ := joint K E
  letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom a.symm.toAlgHom
  letI : IsAbelianGalois ℚ B := IsAbelianGalois.of_algHom b.symm.toAlgHom
  letI : IsCyclotomicExtension {2^(r+2)} ℚ B := IsCyclotomicExtension.equiv _ _ _ b
  have ha := a.toLinearEquiv.finrank_eq.symm.trans hk
  have hb : Module.finrank ℚ B = 2^r*2 := (cyclo_deg (r+1) B).trans (pow_succ _ _)
  obtain ⟨hab,hc,hexp⟩ := comp_bound L _ A B ha hb (cyclo_pow r hr B) hs
  have hur := away_sup L 2 A B (away_hom A K a.symm.toAlgHom 2 hu) (cyclo_away (r+1) B) hs
  let f := A.val.comp a.toAlgHom
  have ht : IsTotallyComplex L := by
    letI := f.toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra K L
  have hd := degree_bound L r hur hc hexp
  have he := Nat.dvd_antisymm hd (show 2^r * 2 ∣ Module.finrank ℚ L from
    ⟨Module.finrank B L,by rw [← hb,Module.finrank_mul_finrank]⟩)
  have hB := intermediate_eq_top_of_finrank_eq L B _ (by positivity) hb he
  let e := (b.trans (IntermediateField.equivOfEq hB)).trans IntermediateField.topEquiv
  exact ⟨e.symm.toAlgHom.comp f⟩
end NFComplex
