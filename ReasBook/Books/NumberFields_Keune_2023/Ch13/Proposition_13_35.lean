/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_RayCharacterBase
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch20.Lemma_20_40
public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassTransitions

/-! # Proposition 13.15 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain
open NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

/-- A ray principal factor makes an ideal coprime to the larger modulus while
preserving its class for the smaller modulus. -/
theorem exists_oneMod_mul_toPrincipalIdeal_mem_coprimeSubgroup {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫)
    (J : 𝔪.coprimeSubgroup) :
    ∃ a ∈ 𝔪.oneModSubgroup,
      (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * toPrincipalIdeal (𝓞 K) K a ∈ 𝔫.coprimeSubgroup := by
  classical
  have hf : {p : HeightOneSpectrum (𝓞 K) | 0 < 𝔫.finiteExponent p}.Finite := by
    apply (Ideal.finite_factors (show 𝔫.finitePart ≠ 0 from 𝔫.finitePart_ne_bot)).subset
    intro p hp
    exact (Associates.count_ne_zero_iff_dvd 𝔫.finitePart_ne_bot p.irreducible).mp
      (Nat.ne_of_gt hp)
  let S := hf.toFinset
  let j (p : HeightOneSpectrum (𝓞 K)) :=
    FractionalIdeal.count K p (J.1 : FractionalIdeal (𝓞 K)⁰ K)
  have hj (p : HeightOneSpectrum (𝓞 K)) (hp : 0 < 𝔪.finiteExponent p) : j p = 0 :=
    J.2 p hp
  have hle (p : HeightOneSpectrum (𝓞 K)) : 𝔪.finiteExponent p ≤ 𝔫.finiteExponent p := by
    let P := Associates.mk p.asIdeal
    have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
    have hm : Associates.mk 𝔪.finitePart ≠ 0 := Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot
    have hn : Associates.mk 𝔫.finitePart ≠ 0 := Associates.mk_ne_zero.mpr 𝔫.finitePart_ne_bot
    have hmn : Associates.mk 𝔪.finitePart ≤ Associates.mk 𝔫.finitePart :=
      Associates.mk_le_mk_iff_dvd.mpr h.1
    have hpow : P ^ 𝔪.finiteExponent p ≤ Associates.mk 𝔪.finitePart :=
      (Associates.prime_pow_dvd_iff_le hm hP).mpr le_rfl
    exact (Associates.prime_pow_dvd_iff_le hn hP).mp (hpow.trans hmn)
  let c (p : HeightOneSpectrum (𝓞 K)) : p.adicCompletion K :=
    if 0 < 𝔪.finiteExponent p then 1 else
      Classical.choose (p.valuedAdicCompletion_surjective K (WithZero.exp (-j p)))
  have hc (p : HeightOneSpectrum (𝓞 K)) : Valued.v (c p) = WithZero.exp (-j p) := by
    by_cases hp : 0 < 𝔪.finiteExponent p
    · simp [c, hp, hj p hp]
    · simpa only [c, if_neg hp] using
        Classical.choose_spec (p.valuedAdicCompletion_surjective K (WithZero.exp (-j p)))
  have hc0 (p : HeightOneSpectrum (𝓞 K)) : c p ≠ 0 := by
    intro he
    have hz := hc p
    rw [he, Valuation.map_zero] at hz
    exact WithZero.exp_ne_zero hz.symm
  let e (p : HeightOneSpectrum (𝓞 K)) : ℤ := -(max 1 (𝔪.finiteExponent p) : ℕ)
  let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
    {x | Valued.v (c p * x - 1) ≤ WithZero.exp (e p)}
  let A (v : InfinitePlace K) : Set v.Completion :=
    {x | x ≠ 0 ∧ ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv x}
  have hFo (p : HeightOneSpectrum (𝓞 K)) : IsOpen (F p) := by
    let B : Set (p.adicCompletion K) := {x | Valued.v x ≤ WithZero.exp (e p)}
    obtain ⟨b, hb⟩ := p.valuedAdicCompletion_surjective K (WithZero.exp (e p))
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at hb
      exact WithZero.exp_ne_zero hb.symm
    have hBall : B = Homeomorph.mulLeft₀ b hb0 '' (p.adicCompletionIntegers K : Set _) := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, B]
      constructor
      · intro hx
        refine ⟨b⁻¹ * x, ?_, ?_⟩
        · rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul,
            Valuation.map_inv, hb,
            inv_mul_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero))]
          exact hx
        · change b * (b⁻¹ * x) = x
          rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
      · rintro ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers] at hx
        change Valued.v (b * x) ≤ _
        rw [Valuation.map_mul, ← hb]
        simpa only [mul_one] using mul_le_mul_right hx (Valued.v b)
    have hB := hBall ▸ (Homeomorph.mulLeft₀ b hb0).isOpenMap _ (Valued.isOpen_valuationSubring _)
    exact hB.preimage ((continuous_const.mul continuous_id).sub continuous_const)
  have hFn (p : HeightOneSpectrum (𝓞 K)) : (F p).Nonempty := by
    refine ⟨(c p)⁻¹, ?_⟩
    change Valued.v (c p * (c p)⁻¹ - 1) ≤ _
    rw [mul_inv_cancel₀ (hc0 p), sub_self, map_zero]
    exact zero_le
  have hAo (v : InfinitePlace K) : IsOpen (A v) := by
    apply (isOpen_ne (x := (0 : v.Completion))).inter
    change IsOpen {x : v.Completion | ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv x}
    by_cases hv : v.IsReal
    · convert isOpen_lt continuous_const (Completion.isometry_extensionEmbeddingOfIsReal hv).continuous using 1
      · ext x
        exact ⟨fun h ↦ h hv, fun h _ ↦ h⟩
    · have he : {x : v.Completion |
          ∀ hv' : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv' x} = Set.univ :=
        Set.eq_univ_of_forall fun _ hv' ↦ (hv hv').elim
      rw [he]
      exact isOpen_univ
  have hAn (v : InfinitePlace K) : (A v).Nonempty :=
    ⟨1, one_ne_zero, fun _ ↦ by simp⟩
  obtain ⟨a, haF, haA⟩ := exists_mixed_approx K S F A (fun p _ ↦ hFo p) (fun p _ ↦ hFn p) hAo hAn
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have ha0 : a ≠ 0 := fun hz ↦ (haA w).1 (by rw [hz, map_zero])
  let α := Units.mk0 a ha0
  refine ⟨α, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    have ha := haF p (hf.mem_toFinset.mpr (lt_of_lt_of_le hp (hle p)))
    change Valued.v (c p * algebraMap K (p.adicCompletion K) a - 1) ≤ _ at ha
    rw [show c p = 1 by simp [c, hp], one_mul, ← map_one (algebraMap K (p.adicCompletion K)),
      ← map_sub] at ha
    have hpa : Valued.v (algebraMap K (p.adicCompletion K) (a - 1)) = p.valuation K (a - 1) :=
      p.valuedAdicCompletion_eq_valuation' (a - 1)
    rw [hpa] at ha
    exact ha.trans (WithZero.exp_le_exp.mpr (by dsimp [e]; omega))
  · intro v hv hr
    have ha := (haA v).2 hr
    change 0 < Completion.extensionEmbeddingOfIsReal hr
      (↑((WithAbs.equiv v.1).symm a) : v.Completion) at ha
    rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply] at ha
    exact ha
  · intro p hp
    have ha := haF p (hf.mem_toFinset.mpr hp)
    change Valued.v (c p * algebraMap K (p.adicCompletion K) a - 1) ≤ _ at ha
    have hsmall : WithZero.exp (e p) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      dsimp [e]
      omega
    have he := (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).map_eq_of_sub_lt
      ((ha.trans_lt hsmall).trans_eq (map_one Valued.v).symm)
    have hpa : Valued.v (algebraMap K (p.adicCompletion K) a) = p.valuation K (α : K) :=
      p.valuedAdicCompletion_eq_valuation' a
    rw [map_one, map_mul, hc, hpa, valuation_toPrincipalIdeal p α,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at he
    change FractionalIdeal.count K p (J.1.val * (toPrincipalIdeal (𝓞 K) K α).val) = 0
    rw [FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _)]
    change j p + _ = _
    omega

theorem RayClassGroup.transition_surjective_mk_of_dvd {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (J : 𝔪.coprimeSubgroup) :
    ∃ I : 𝔫.coprimeSubgroup,
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ 𝔪.coprimeSubgroup ∧
        RayClassGroup.transition ((Modulus.le_iff_dvd 𝔪 𝔫).mpr h) (RayClassGroup.mk 𝔫 I) =
          RayClassGroup.mk 𝔪 J := by
  have hle := (Modulus.le_iff_dvd 𝔪 𝔫).mpr h
  obtain ⟨a, ha, hI⟩ := exists_oneMod_mul_toPrincipalIdeal_mem_coprimeSubgroup hle J
  let I : 𝔫.coprimeSubgroup := ⟨J.1 * toPrincipalIdeal (𝓞 K) K a, hI⟩
  refine ⟨I, Modulus.coprimeSubgroup_le hle I.2, ?_⟩
  rw [RayClassGroup.transition_mk]
  let T := 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup
  let x : 𝔪.coprimeSubgroup := ⟨I.1, Modulus.coprimeSubgroup_le hle I.2⟩
  have hx : J⁻¹ * x ∈ T := by
    change J.1⁻¹ * I.1 ∈ 𝔪.raySubgroup
    rw [show J.1⁻¹ * I.1 = toPrincipalIdeal (𝓞 K) K a by dsimp [I]; group]
    exact ⟨a, ha, rfl⟩
  have hx' : RayClassGroup.mk 𝔪 (J⁻¹ * x) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  rw [map_mul, map_inv] at hx'
  exact inv_mul_eq_one.mp hx' |>.symm

theorem RayClassGroup.transition_surjective_of_dvd {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) :
    Function.Surjective (RayClassGroup.transition ((Modulus.le_iff_dvd 𝔪 𝔫).mpr h)) := by
  intro x
  obtain ⟨J, rfl⟩ := QuotientGroup.mk'_surjective (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup) x
  obtain ⟨I, _, hI⟩ := RayClassGroup.transition_surjective_mk_of_dvd h J
  exact ⟨RayClassGroup.mk 𝔫 I, hI⟩

end Modulus

end NumberField
