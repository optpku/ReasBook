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
public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Unramified

@[expose] public noncomputable section
open scoped NumberField

namespace NFUnique

open scoped NumberField Pointwise IsMulCommutative
open Ideal IsGaloisGroup

/-- In an abelian Galois extension, inertia is unchanged by translation
of the prime ideal. -/
private lemma inertia_le_smul
    (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (P : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) :
    P.inertia Gal(L/ℚ) ≤ (σ • P).inertia Gal(L/ℚ) := by
  intro τ hτ x
  change τ • x - x ∈ σ • P
  have hx : τ • (σ⁻¹ • x) - σ⁻¹ • x ∈ P := hτ (σ⁻¹ • x)
  rw [← smul_inv_smul σ x, ← mul_smul τ σ, mul_comm τ σ,
    mul_smul, ← smul_sub]
  simpa using hx

set_option maxHeartbeats 1500000 in
/-- An unramified rational prime has trivial inertia. -/
private lemma inertia_eq_bot_of_unramified
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime)
    (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))]
    (hu : Algebra.IsUnramifiedIn (𝓞 L)
      (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    P.inertia Gal(L/ℚ) = ⊥ := by
  let r : Ideal ℤ := Ideal.span ({(q : ℤ)} : Set ℤ)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hr0 : r ≠ ⊥ := by
    simpa [r, Ideal.span_singleton_eq_bot] using hq0
  haveI hr : r.IsPrime := by
    exact (Ideal.span_singleton_prime hq0).mpr
      (Nat.prime_iff_prime_int.mp hq)
  haveI hrm : r.IsMaximal := hr.isMaximal hr0
  haveI hPr : P.LiesOver r := inferInstance
  haveI hu' : Algebra.IsUnramifiedIn (𝓞 L) r := hu
  have he : Ideal.ramificationIdxIn r (𝓞 L) = 1 := by
    rw [ramificationIdxIn_eq_ramificationIdx
      (p := r) (P := P) (G := Gal(L/ℚ))]
    exact hu'.ramificationIdx_eq_one hPr
  have hc : Nat.card (P.inertia Gal(L/ℚ)) = 1 := by
    rw [card_inertia_eq_ramificationIdxIn
      (p := r) (P := P) (G := Gal(L/ℚ))]
    exact he
  exact (Subgroup.eq_of_le_of_card_ge bot_le
    (by simpa using hc.le)).symm

set_option maxHeartbeats 1500000 in
/-- If an abelian number field is unramified away from `p`, the inertia
subgroup of any prime above `p` is the entire Galois group. -/
lemma inertia_top
    (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : ∀ q : ℕ, q.Prime → q ≠ p →
      Algebra.IsUnramifiedIn (𝓞 L)
        (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    Q.inertia Gal(L/ℚ) = ⊤ := by
  let F : IntermediateField ℚ L :=
    IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  have hfix : F.fixingSubgroup = Q.inertia Gal(L/ℚ) := by
    exact IntermediateField.fixingSubgroup_fixedField _
  have hall : ∀ q : ℕ, q.Prime →
      Algebra.IsUnramifiedIn (𝓞 F)
        (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
    intro q hq
    apply (unr_iff L F q hq).mpr
    intro P hP
    haveI hPprime : P.IsPrime := hP.1
    haveI hPover : P.LiesOver
        (Ideal.span ({(q : ℤ)} : Set ℤ)) := hP.2
    rw [hfix]
    by_cases heq : q = p
    · subst q
      let r : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hr0 : r ≠ ⊥ := by
        simpa [r, Ideal.span_singleton_eq_bot] using hp0
      haveI hr : r.IsPrime := by
        exact (Ideal.span_singleton_prime hp0).mpr
          (Nat.prime_iff_prime_int.mp hq)
      haveI hrm : r.IsMaximal := hr.isMaximal hr0
      haveI hPr : P.LiesOver r := inferInstance
      haveI hQr : Q.LiesOver r := inferInstance
      obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isGaloisGroup
        (p := r) (P := P) (Q := Q) (G := Gal(L/ℚ))
      rw [← hσ]
      exact inertia_le_smul L P σ
    · rw [inertia_eq_bot_of_unramified L q hq P (h q hq heq)]
      exact bot_le
  have hdeg : Module.finrank ℚ F = 1 := by
    by_contra hne
    obtain ⟨q, hq, hram⟩ :=
      NumberField.exists_not_isUnramifiedIn (K := ↥F) (𝒪 := 𝓞 F) hne
    exact hram (hall q hq)
  have hF : F = ⊥ := by
    exact IntermediateField.finrank_eq_one_iff.mp hdeg
  rw [← hfix, hF]
  simp

end NFUnique

open scoped NumberField
open Ideal IsGaloisGroup

namespace NFUnique

set_option maxHeartbeats 1500000 in
lemma total (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : Q.inertia Gal(L/ℚ) = ⊤) :
    Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) = Q ^ Module.finrank ℚ L ∧
      Ideal.absNorm Q = p := by
  let J : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hJ0 : J ≠ ⊥ := by
    exact Ideal.span_singleton_eq_bot.not.mpr hpZ
  haveI hJprime : J.IsPrime := by
    exact (Ideal.span_singleton_prime hpZ).mpr (Nat.prime_iff_prime_int.mp hp)
  haveI hJmax : J.IsMaximal := hJprime.isMaximal hJ0
  haveI : Q.LiesOver J := by
    unfold J
    infer_instance
  haveI : NeZero p := ⟨hp0⟩
  haveI : Finite (ℤ ⧸ J) := by
    unfold J
    exact Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  haveI : Finite J.ResidueField := by
    let f : (ℤ ⧸ J) × (ℤ ⧸ J) → J.ResidueField :=
      fun x => algebraMap (ℤ ⧸ J) J.ResidueField x.1 /
        algebraMap (ℤ ⧸ J) J.ResidueField x.2
    refine Finite.of_surjective f ?_
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (ℤ ⧸ J) x
    exact ⟨(a, b), rfl⟩
  have hmap : J.map (algebraMap ℤ (𝓞 L)) =
      Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) := by
    unfold J
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmap0 : J.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    rw [hmap]
    apply Ideal.span_singleton_eq_bot.not.mpr
    exact_mod_cast hp0
  have hcard : Nat.card (Q.inertia Gal(L/ℚ)) = Module.finrank ℚ L := by
    rw [h]
    calc
      Nat.card (⊤ : Subgroup Gal(L/ℚ)) = Nat.card Gal(L/ℚ) :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = Module.finrank ℚ L := by
        exact IsGalois.card_aut_eq_finrank ℚ L
  have hram : Q.ramificationIdx ℤ = Module.finrank ℚ L := by
    calc
      Q.ramificationIdx ℤ = Ideal.ramificationIdxIn J (𝓞 L) := by
        symm
        exact ramificationIdxIn_eq_ramificationIdx J Q Gal(L/ℚ)
      _ = Nat.card (Q.inertia Gal(L/ℚ)) := by
        symm
        apply card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ))
      _ = Module.finrank ℚ L := hcard
  have hle : Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) ≤
      Q ^ Module.finrank ℚ L := by
    rw [← hmap, ← hram, ← Ideal.ramificationIdx'_eq_ramificationIdx' J Q hmap0]
    apply Ideal.le_pow_ramificationIdx'
  have hJnorm : Ideal.absNorm J = p := by
    unfold J
    rw [Ideal.absNorm_span_natCast]
    simp
  have hQnorm : p ^ Q.inertiaDeg ℤ = Ideal.absNorm Q := by
    rw [← hJnorm]
    apply Ideal.absNorm_pow_inertiaDeg
  have hf : Q.inertiaDeg ℤ ≠ 0 := by
    intro hf0
    rw [hf0, pow_zero] at hQnorm
    have htop : Q = ⊤ := Ideal.absNorm_eq_one_iff.mp hQnorm.symm
    exact (inferInstance : Q.IsPrime).ne_top htop
  have hpdvd : p ∣ Ideal.absNorm Q := by
    rw [← hQnorm]
    exact dvd_pow_self p hf
  have hspanNorm : Ideal.absNorm (Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L))) =
      p ^ Module.finrank ℚ L := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hdvd : Ideal.absNorm Q ^ Module.finrank ℚ L ∣
      p ^ Module.finrank ℚ L := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [map_pow, hspanNorm] at hd
    exact hd
  have hpow : Ideal.absNorm Q ^ Module.finrank ℚ L =
      p ^ Module.finrank ℚ L := by
    exact Nat.dvd_antisymm hdvd (pow_dvd_pow_of_dvd hpdvd _)
  have hn : Module.finrank ℚ L ≠ 0 :=
    ne_of_gt (Module.finrank_pos (R := ℚ) (M := L))
  have hnorm : Ideal.absNorm Q = p := by
    rcases lt_trichotomy (Ideal.absNorm Q) p with hlt | heq | hgt
    · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne hpow)
    · exact heq
    · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne hpow.symm)
  refine ⟨?_, hnorm⟩
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hKnorm : Ideal.absNorm K = 1 := by
    have heq := hspanNorm
    rw [hK, map_mul, map_pow, hnorm] at heq
    have hpos : 0 < p ^ Module.finrank ℚ L := pow_pos hp.pos _
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [mul_one]
    exact heq
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hKnorm
  rw [hK, hKtop, Ideal.mul_top]

end NFUnique

open scoped NumberField

namespace NFUnique

set_option maxHeartbeats 1500000 in
theorem diff_pow (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 F)) [P.IsMaximal]
    (hn : Ideal.absNorm P = p)
    (hd : NumberField.discr F = (p : ℤ) ^ (2 * (p - 1)))
    (hP : Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) = P ^ p)
    (lo : P ^ 2 * differentIdeal ℤ (𝓞 F) ≤
      Ideal.span ({((p ^ 2 : ℕ) : 𝓞 F)} : Set (𝓞 F))) :
    differentIdeal ℤ (𝓞 F) ^ p =
      (Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F))) ^ (2 * (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hP0 : P ≠ 0 := by
    intro h
    apply hp0
    rw [← hn, h, map_zero]
  have hexp : 2 + 2 * (p - 1) = p * 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) =
      p ^ (2 * (p - 1)) := by
    simpa [hd] using NumberField.absNorm_differentIdeal F (𝓞 F)
  rw [Nat.cast_pow, ← Ideal.span_singleton_pow, hP, ← pow_mul] at lo
  have hnorm : Ideal.absNorm (P ^ 2 * differentIdeal ℤ (𝓞 F)) =
      p ^ (p * 2) := by
    rw [map_mul, map_pow, hn, hD, ← pow_add, hexp]
  have heq : P ^ 2 * differentIdeal ℤ (𝓞 F) = P ^ (p * 2) := by
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr lo
    have hJn : Ideal.absNorm J = 1 := by
      rw [hJ, map_mul, map_pow, hn] at hnorm
      exact mul_left_cancel₀ (pow_ne_zero (p * 2) hp0)
        (hnorm.trans (mul_one _).symm)
    have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJn
    rw [hJ, hJtop, ← Ideal.one_eq_top, mul_one]
  have hdiff : differentIdeal ℤ (𝓞 F) = P ^ (2 * (p - 1)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hP0)
    rw [heq, ← pow_add, hexp]
  rw [hdiff, hP, ← pow_mul, ← pow_mul, Nat.mul_comm (2 * (p - 1)) p]

set_option maxHeartbeats 1500000 in
theorem rel_pow (L : Type*) [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (p : ℕ)
    (hb : differentIdeal ℤ (𝓞 F) ^ p =
      (Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F))) ^ (2 * (p - 1))) :
    differentIdeal ℤ (𝓞 L) ^ p =
      differentIdeal (𝓞 F) (𝓞 L) ^ p *
        (Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L))) ^ (2 * (p - 1)) := by
  letI : Module.Finite (𝓞 F) (𝓞 L) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 L)
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal
    (A := ℤ) (B := 𝓞 F) (C := 𝓞 L), mul_pow]
  rw [← Ideal.map_pow, hb, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, map_natCast]

end NFUnique
