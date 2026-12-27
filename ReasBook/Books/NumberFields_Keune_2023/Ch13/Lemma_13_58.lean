/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_56_Conductor
public import NumberFields_Keune_2023.Ch13.Remark_13_45_IdealValue

/-! # Lemma 13.29 · Keune, *Number Fields* -/

@[expose] public section

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

theorem DirichletChar.eq_of_forall_coprimeIdeal {𝔪 : Modulus K}
    {χ₁ χ₂ : DirichletChar K 𝔪}
    (h : ∀ I : 𝔪.coprimeSubgroup,
      χ₁ (RayClassGroup.mk 𝔪 I) = χ₂ (RayClassGroup.mk 𝔪 I)) :
    χ₁ = χ₂ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective x
  exact h I

theorem DirichletChar.eq_iff_forall_coprimeIdeal {𝔪 : Modulus K}
    {χ₁ χ₂ : DirichletChar K 𝔪} :
    χ₁ = χ₂ ↔ ∀ I : 𝔪.coprimeSubgroup,
      χ₁ (RayClassGroup.mk 𝔪 I) = χ₂ (RayClassGroup.mk 𝔪 I) := by
  constructor
  · rintro rfl I
    rfl
  · exact DirichletChar.eq_of_forall_coprimeIdeal

/-- Compare global characters at a common modulus.
If characters at their two original levels agree on every ideal prime to
a common multiple, their global characters agree. -/
theorem rayCharacterPullback_eq_of_coprimeIdeal_agreement
    {m₁ m₂ n : Modulus K} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n)
    (χ₁ : DirichletChar K m₁) (χ₂ : DirichletChar K m₂)
    (h : ∀ I : n.coprimeSubgroup,
      χ₁ (RayClassGroup.mk m₁ ⟨I.1, coprimeSubgroup_le h₁ I.2⟩) =
      χ₂ (RayClassGroup.mk m₂ ⟨I.1, coprimeSubgroup_le h₂ I.2⟩)) :
    rayCharacterPullback m₁ χ₁ = rayCharacterPullback m₂ χ₂ := by
  rw [← rayCharacterPullback_comp_transition h₁ χ₁,
    ← rayCharacterPullback_comp_transition h₂ χ₂]
  congr 1
  apply DirichletChar.eq_of_forall_coprimeIdeal
  intro I
  change χ₁ (RayClassGroup.transition h₁ (RayClassGroup.mk n I)) =
    χ₂ (RayClassGroup.transition h₂ (RayClassGroup.mk n I))
  rw [RayClassGroup.transition_mk, RayClassGroup.transition_mk]
  exact h I

set_option maxHeartbeats 1800000 in
/-- Every ray class has a representative that is a nonzero integral ideal coprime to the
finite part of the modulus. -/
theorem RayClassGroup.mk_integral_surjective (n : Modulus K) (C : n.RayClassGroup) :
    ∃ (a : (Ideal (𝓞 K))⁰) (ha : FractionalIdeal.mk0 K a ∈ n.coprimeSubgroup),
      RayClassGroup.mk n ⟨FractionalIdeal.mk0 K a, ha⟩ = C := by
  classical
  obtain ⟨J, rfl⟩ := RayClassGroup.mk_surjective n C
  let R := 𝓞 K
  let I : FractionalIdeal R⁰ K := J.1
  let L : FractionalIdeal R⁰ K := (J.1⁻¹ : (FractionalIdeal R⁰ K)ˣ).val
  let U : Submodule R K := I
  let V : Submodule R K := L
  have hIL : I * L = 1 := J.1.val_inv
  have hone (z : K) : z ∈ (1 : FractionalIdeal R⁰ K) ↔
      ∃ a : R, algebraMap R K a = z := by
    rw [FractionalIdeal.mem_one_iff]
  have hUV : (1 : K) ∈ U * V := by
    rw [show U * V = ((I * L : FractionalIdeal R⁰ K) : Submodule R K) from (FractionalIdeal.coe_mul I L).symm, FractionalIdeal.mem_coe]
    rw [hIL, hone]
    exact ⟨1, map_one _⟩
  have hinv (y : K) (hy : y ∈ V) (z : K) (hz : z ∈ U) :
      ∃ a : R, algebraMap R K a = z * y := by
    have h : z * y ∈ I * L := FractionalIdeal.mul_mem_mul hz hy
    rw [hIL, hone] at h
    exact h
  let D : Ideal R :=
    { carrier := {b | ∀ z ∈ U, ∃ a : R,
        algebraMap R K a = algebraMap R K b * z}
      zero_mem' := by
        intro z hz
        exact ⟨0, by simp⟩
      add_mem' := by
        intro b c hb hc z hz
        obtain ⟨a, ha⟩ := hb z hz
        obtain ⟨d, hd⟩ := hc z hz
        exact ⟨a + d, by rw [map_add, map_add, ha, hd, add_mul]⟩
      smul_mem' := by
        intro r b hb z hz
        obtain ⟨a, ha⟩ := hb z hz
        refine ⟨r * a, ?_⟩
        change algebraMap R K (r * a) = algebraMap R K (r * b) * z
        rw [map_mul, map_mul, ha, mul_assoc] }
  have clearDen (T : Submonoid R)
      (hloc : ∀ t ∈ U, ∃ b : T, ∃ a : R,
        algebraMap R K a = t * algebraMap R K b.val) :
      ∃ b : T, b.val ∈ D := by
    let E : Submodule R K :=
      { carrier := {t | ∃ b : T, ∀ z ∈ U, ∃ a : R,
          algebraMap R K a = algebraMap R K b.val * (t * z)}
        zero_mem' := by
          refine ⟨1, ?_⟩
          intro z hz
          exact ⟨0, by simp⟩
        add_mem' := by
          rintro t s ⟨b, hb⟩ ⟨c, hc⟩
          refine ⟨b * c, ?_⟩
          intro z hz
          obtain ⟨a, ha⟩ := hb z hz
          obtain ⟨d, hd⟩ := hc z hz
          refine ⟨c.val * a + b.val * d, ?_⟩
          change algebraMap R K (c.val * a + b.val * d) =
            algebraMap R K (b.val * c.val) * ((t + s) * z)
          rw [map_add, map_mul, map_mul, map_mul, ha, hd]
          ring
        smul_mem' := by
          rintro r t ⟨b, hb⟩
          refine ⟨b, ?_⟩
          intro z hz
          obtain ⟨a, ha⟩ := hb z hz
          refine ⟨r * a, ?_⟩
          rw [map_mul, ha, Algebra.smul_def]
          ring }
    have hle : U * V ≤ E := by
      rw [Submodule.mul_le]
      intro t ht y hy
      obtain ⟨b, a, ha⟩ := hloc t ht
      refine ⟨b, ?_⟩
      intro z hz
      obtain ⟨d, hd⟩ := hinv y hy z hz
      refine ⟨a * d, ?_⟩
      rw [map_mul, ha, hd]
      ring
    obtain ⟨b, hb⟩ := hle hUV
    refine ⟨b, ?_⟩
    intro z hz
    simpa only [one_mul] using hb z hz
  have hnot (p : HeightOneSpectrum R) (hp : 0 < n.finiteExponent p) :
      ¬ D ≤ p.asIdeal := by
    have hloc : ∀ t ∈ U, ∃ b : p.asIdeal.primeCompl, ∃ a : R,
        algebraMap R K a = t * algebraMap R K b.val := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        exact ⟨1, 0, by simp⟩
      let u : Kˣ := Units.mk0 t ht0
      have hle : (toPrincipalIdeal R K u : FractionalIdeal R⁰ K) ≤ I := by
        rw [coe_toPrincipalIdeal]
        exact FractionalIdeal.spanSingleton_le_iff_mem.mpr ht
      have hne : (toPrincipalIdeal R K u : FractionalIdeal R⁰ K) ≠ 0 :=
        (toPrincipalIdeal R K u).ne_zero
      have hI : I ≠ 0 := J.1.ne_zero
      have hc : FractionalIdeal.count K p I ≤
          FractionalIdeal.count K p
            (toPrincipalIdeal R K u : FractionalIdeal R⁰ K) := by
        apply FractionalIdeal.count_mono K p <;> assumption
      have hz : FractionalIdeal.count K p I = 0 := J.2 p hp
      rw [hz] at hc
      have hv : p.valuation K t ≤ 1 := by
        change p.valuation K (u : K) ≤ 1
        rw [valuation_toPrincipalIdeal p u]
        simpa only [WithZero.exp_zero] using
          (WithZero.exp_le_exp.mpr (neg_nonpos.mpr hc))
      obtain ⟨a, b, hab⟩ := p.exists_primeCompl_mul_eq_of_integer t hv
      exact ⟨b, a, hab.symm⟩
    obtain ⟨b, hb⟩ := clearDen p.asIdeal.primeCompl hloc
    intro h
    exact b.property (h hb)
  have hsup : D ⊔ n.finitePart = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
    have hDP : D ≤ P := le_sup_left.trans hle
    have hnP : n.finitePart ≤ P := le_sup_right.trans hle
    have hP0 : P ≠ ⊥ := by
      intro h0
      rw [h0] at hnP
      exact n.finitePart_ne_bot (bot_unique hnP)
    let p : HeightOneSpectrum R := ⟨P, hP.isPrime, hP0⟩
    have hp : 0 < n.finiteExponent p := by
      apply Nat.pos_of_ne_zero
      exact (Associates.count_ne_zero_iff_dvd n.finitePart_ne_bot
        p.irreducible).mpr (Ideal.dvd_iff_le.mpr hnP)
    exact hnot p hp hDP
  obtain ⟨b, hb, hb0, hb1⟩ :
      ∃ b : R, b ∈ D ∧ b ≠ 0 ∧ b - 1 ∈ n.finitePart := by
    by_cases htop : n.finitePart = ⊤
    · have hloc : ∀ t ∈ U, ∃ b : R⁰, ∃ a : R,
          algebraMap R K a = t * algebraMap R K b.val := by
        intro t ht
        obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors R) t
        exact ⟨d, a, had.symm⟩
      obtain ⟨d, hd⟩ := clearDen R⁰ hloc
      refine ⟨d.val, hd, nonZeroDivisors.ne_zero d.property, ?_⟩
      rw [htop]
      exact Submodule.mem_top
    · have h1 : (1 : R) ∈ D ⊔ n.finitePart := by
        rw [hsup]
        exact Submodule.mem_top
      obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp h1
      refine ⟨b, hb, ?_, ?_⟩
      · intro h0
        rw [h0, zero_add] at he
        apply htop
        apply (Ideal.eq_top_iff_one _).mpr
        exact he ▸ hc
      · rw [← he, show b - (b + c) = -c by ring]
        exact n.finitePart.neg_mem hc
  have hb2 : b ^ 2 ∈ D := by
    rw [sq]
    exact D.mul_mem_left b hb
  have hb2m : b ^ 2 - 1 ∈ n.finitePart := by
    rw [show b ^ 2 - 1 = (b + 1) * (b - 1) by ring]
    exact n.finitePart.mul_mem_left (b + 1) hb1
  have hbk : algebraMap R K b ≠ 0 := by
    intro h
    apply hb0
    exact IsFractionRing.injective R K (h.trans (map_zero _).symm)
  let α : Kˣ := Units.mk0 (algebraMap R K b ^ 2) (pow_ne_zero 2 hbk)
  have hα : (α : K) = algebraMap R K (b ^ 2) := (map_pow _ b 2).symm
  have hmod : α ∈ n.oneModSubgroup := by
    constructor
    · intro p hp
      have hpow : n.finitePart ≤ p.asIdeal ^ n.finiteExponent p := by
        apply Ideal.dvd_iff_le.mp
        apply Associates.mk_le_mk_iff_dvd.mp
        rw [Associates.mk_pow]
        exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr n.finitePart_ne_bot)
          p.associates_irreducible).mpr le_rfl
      have hm : b ^ 2 - 1 ∈ p.asIdeal ^ n.finiteExponent p := hpow hb2m
      rw [← p.intValuation_le_pow_iff_mem] at hm
      rw [hα, ← map_one (algebraMap R K), ← map_sub]
      rw [p.valuation_of_algebraMap]
      exact hm
    · intro v hv hr
      change 0 < v.embedding_of_isReal hr ((algebraMap R K b) ^ 2)
      rw [map_pow]
      apply sq_pos_of_ne_zero
      intro h
      apply hbk
      exact (v.embedding_of_isReal hr).injective (h.trans (map_zero _).symm)
  have hprincipal : toPrincipalIdeal R K α ∈ n.coprimeSubgroup := by
    intro p hp
    let w := p.valuation K
    have hsmall : w ((α : K) - 1) < 1 := by
      apply lt_of_le_of_lt (hmod.1 p hp)
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact neg_lt_zero.mpr (by exact_mod_cast hp)
    have hval : p.valuation K (α : K) = 1 := by
      have hu := w.map_add ((α : K) - 1) 1
      rw [sub_add_cancel, map_one, max_eq_right hsmall.le] at hu
      have hl := w.map_add (1 - (α : K)) (α : K)
      rw [sub_add_cancel, map_one, ← neg_sub, w.map_neg] at hl
      exact le_antisymm hu ((le_max_iff.mp hl).resolve_left (not_le.mpr hsmall))
    rw [valuation_toPrincipalIdeal p α, ← WithZero.exp_zero] at hval
    exact neg_eq_zero.mp (le_antisymm
      (WithZero.exp_le_exp.mp hval.le) (WithZero.exp_le_exp.mp hval.ge))
  let x : n.coprimeSubgroup := J * ⟨toPrincipalIdeal R K α, hprincipal⟩
  have hxle : (x.1 : FractionalIdeal R⁰ K) ≤ 1 := by
    change I * (toPrincipalIdeal R K α : FractionalIdeal R⁰ K) ≤ 1
    rw [coe_toPrincipalIdeal]
    apply FractionalIdeal.coe_le_coe.mp
    rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
    rw [Submodule.mul_le]
    intro y hy z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    change y * (α : K) ∈ (1 : FractionalIdeal R⁰ K)
    rw [mul_comm, hα, hone]
    exact hb2 y hy
  rw [FractionalIdeal.le_one_iff_exists_coeIdeal] at hxle
  obtain ⟨a, ha⟩ := hxle
  have haeq : (a : FractionalIdeal R⁰ K) =
      (x.1 : FractionalIdeal R⁰ K) := by
    exact ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply x.1.ne_zero
    rw [← haeq, h0]
    simp
  let a' : (Ideal R)⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩
  have hunit : FractionalIdeal.mk0 K a' = x.1 := Units.ext haeq
  have hac : FractionalIdeal.mk0 K a' ∈ n.coprimeSubgroup := by
    rw [hunit]
    exact x.2
  refine ⟨a', hac, ?_⟩
  have heq : (⟨FractionalIdeal.mk0 K a', hac⟩ : n.coprimeSubgroup) = x :=
    Subtype.ext hunit
  rw [heq]
  have hquot : RayClassGroup.mk n (J⁻¹ * x) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    change J.1⁻¹ * x.1 ∈ n.raySubgroup
    change J.1⁻¹ * (J.1 * toPrincipalIdeal R K α) ∈ n.raySubgroup
    rw [inv_mul_cancel_left]
    exact ⟨α, hmod, rfl⟩
  calc
    RayClassGroup.mk n x = RayClassGroup.mk n (J * (J⁻¹ * x)) := by
      rw [mul_inv_cancel_left]
    _ = RayClassGroup.mk n J := by
      rw [map_mul, hquot, mul_one]

theorem rayCharacterPullback_eq_of_integralIdeal_agreement
    {m₁ m₂ : Modulus K} (m : Modulus K) (χ₁ : DirichletChar K m₁) (χ₂ : DirichletChar K m₂)
    (h : ∀ a : (Ideal (𝓞 K))⁰, FractionalIdeal.mk0 K a ∈ m.coprimeSubgroup →
      (primitiveCharacter χ₁).idealValue a = (primitiveCharacter χ₂).idealValue a) :
    rayCharacterPullback m₁ χ₁ = rayCharacterPullback m₂ χ₂ := by
  let n := (conductor χ₁ ⊔ conductor χ₂) ⊔ m
  have h₁ : conductor χ₁ ≤ n := le_sup_left.trans le_sup_left
  have h₂ : conductor χ₂ ≤ n := le_sup_right.trans le_sup_left
  have hm : m ≤ n := le_sup_right
  rw [← rayCharacterPullback_eq_of_induces (primitiveCharacter_induces χ₁),
    ← rayCharacterPullback_eq_of_induces (primitiveCharacter_induces χ₂)]
  rw [← rayCharacterPullback_comp_transition h₁, ← rayCharacterPullback_comp_transition h₂]
  congr 1
  apply MonoidHom.ext
  intro C
  obtain ⟨a, ha, rfl⟩ := RayClassGroup.mk_integral_surjective n C
  have ha₁ := coprimeSubgroup_le h₁ ha
  have ha₂ := coprimeSubgroup_le h₂ ha
  have hagree := h a (coprimeSubgroup_le hm ha)
  simp only [DirichletChar.idealValue, dif_pos ha₁, dif_pos ha₂] at hagree
  apply Units.ext
  change (((primitiveCharacter χ₁) (RayClassGroup.transition h₁
      (RayClassGroup.mk n ⟨FractionalIdeal.mk0 K a, ha⟩))) : ℂ) =
    (((primitiveCharacter χ₂) (RayClassGroup.transition h₂
      (RayClassGroup.mk n ⟨FractionalIdeal.mk0 K a, ha⟩))) : ℂ)
  simpa only [RayClassGroup.transition_mk] using hagree

end Modulus

end NumberField
