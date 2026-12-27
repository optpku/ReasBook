/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Example_13_30_UnitSign
public import NumberFields_Keune_2023.Ch13.Definition_13_84_ModulusNorm
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch20.Lemma_20_40
public import Mathlib.Algebra.Exact.Basic

/-! # Lemma 13.5 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain
open NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def unitCongruentOneModuloFinitePart (𝔪 : Modulus K) (α : Kˣ) : Prop :=
  ∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
    p.valuation K ((α : K) - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))

/-- Membership in `unitCongruentOneModuloFinitePart 𝔪` unfolds to the congruence conditions at
the finite primes with `v_𝔭(𝔪₀) > 0`. -/
theorem mem_unitCongruentOneModuloFinitePart_iff (𝔪 : Modulus K) {α : Kˣ} :
    𝔪.unitCongruentOneModuloFinitePart α ↔
      ∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        p.valuation K ((α : K) - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ)) :=
  Iff.rfl

/-- The finite congruence conditions of `𝔪` depend only on the finite part `𝔪₀`: for moduli with
the same finite part, `unitCongruentOneModuloFinitePart` agrees. -/
theorem unitCongruentOneModuloFinitePart_congr (𝔪 𝔫 : Modulus K) (α : Kˣ)
    (h : 𝔪.finitePart = 𝔫.finitePart) :
    𝔪.unitCongruentOneModuloFinitePart α ↔ 𝔫.unitCongruentOneModuloFinitePart α := by
  simp [unitCongruentOneModuloFinitePart, finiteExponent, h]

/-- Units congruent to one at the primes of the finite part of the modulus. -/
def oneModSubgroupFinitePart (𝔪 : Modulus K) : Subgroup Kˣ :=
  (ofIdeal 𝔪.finitePart 𝔪.finitePart_ne_bot).oneModSubgroup

theorem mem_oneModSubgroupFinitePart_iff (𝔪 : Modulus K) {α : Kˣ} :
    α ∈ 𝔪.oneModSubgroupFinitePart ↔ 𝔪.unitCongruentOneModuloFinitePart α := by
  simp [oneModSubgroupFinitePart, oneModSubgroup, unitCongruentOneModuloFinitePart,
    finiteExponent, ofIdeal]

theorem mem_oneModSubgroupFinitePart (𝔪 : Modulus K) {α : Kˣ} :
    α ∈ 𝔪.oneModSubgroupFinitePart ↔
      (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        p.valuation K ((α : K) - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))) :=
  mem_oneModSubgroupFinitePart_iff 𝔪

theorem oneModSubgroupFinitePart_le_primeToSubgroup (𝔪 : Modulus K) :
    𝔪.oneModSubgroupFinitePart ≤ 𝔪.primeToSubgroup :=
  oneModSubgroup_le_primeToSubgroup (ofIdeal 𝔪.finitePart 𝔪.finitePart_ne_bot)

/-- The product of sign groups at the real places in the modulus. -/
abbrev realSignGroup (𝔪 : Modulus K) : Type u :=
  {w : InfinitePlace K // w ∈ 𝔪.realPlaces} → Multiplicative (ZMod 2)

/-- The signs at the real places specified by the modulus. -/
def unitSignAtModulus (𝔪 : Modulus K) : Kˣ →* 𝔪.realSignGroup :=
  MonoidHom.pi fun w ↦
    (Pi.evalMonoidHom (fun _ : RealPlace K ↦ Multiplicative (ZMod 2))
      ⟨w.1, w.2.2⟩).comp (unitSign K)

theorem oneModSubgroup_inf_oneModSubgroupFinitePart (𝔪 : Modulus K) :
    𝔪.oneModSubgroup = 𝔪.oneModSubgroupFinitePart ⊓ (𝔪.unitSignAtModulus).ker := by
  ext α
  rw [Subgroup.mem_inf, mem_oneModSubgroupFinitePart_iff, MonoidHom.mem_ker]
  change (_ ∧ (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (α : K))) ↔
    (_ ∧ 𝔪.unitSignAtModulus α = 1)
  apply and_congr_right'
  constructor
  · intro h
    funext w
    exact (unitSignAt_eq_one_iff K α ⟨w.1, w.2.2⟩).2 (h w.1 w.2.1 w.2.2)
  · intro h v hv hr
    exact (unitSignAt_eq_one_iff K α ⟨v, hr⟩).1 (congrFun h ⟨v, hv, hr⟩)

/-- The inclusion of the full congruence subgroup into the finite-part congruence subgroup. -/
def oneModSubgroupSequenceInclusion (𝔪 : Modulus K) :
    𝔪.oneModSubgroup →* 𝔪.oneModSubgroupFinitePart :=
  Subgroup.inclusion ((oneModSubgroup_inf_oneModSubgroupFinitePart 𝔪).le.trans inf_le_left)

theorem oneModSubgroupSequenceInclusion_apply (𝔪 : Modulus K) (α : 𝔪.oneModSubgroup) :
    (oneModSubgroupSequenceInclusion 𝔪 α : Kˣ) = (α : Kˣ) := rfl

/-- The sign homomorphism on units satisfying the finite congruences. -/
def oneModSubgroupSign (𝔪 : Modulus K) :
    𝔪.oneModSubgroupFinitePart →* 𝔪.realSignGroup :=
  𝔪.unitSignAtModulus.comp 𝔪.oneModSubgroupFinitePart.subtype

theorem oneModSubgroupSign_apply (𝔪 : Modulus K) (α : 𝔪.oneModSubgroupFinitePart)
    (w : {w : InfinitePlace K // w ∈ 𝔪.realPlaces}) :
    oneModSubgroupSign 𝔪 α w = unitSignAt K (α : Kˣ) ⟨w.1, w.2.2⟩ := rfl

theorem mulExact_oneModSubgroupSequenceInclusion_oneModSubgroupSign (𝔪 : Modulus K) :
    Function.MulExact (oneModSubgroupSequenceInclusion 𝔪) (oneModSubgroupSign 𝔪) := by
  intro α
  constructor
  · intro h
    refine ⟨⟨α.1, ?_⟩, Subtype.ext rfl⟩
    rw [oneModSubgroup_inf_oneModSubgroupFinitePart]
    exact ⟨α.2, h⟩
  · rintro ⟨α, rfl⟩
    have h : (α : Kˣ) ∈ 𝔪.oneModSubgroupFinitePart ⊓ (𝔪.unitSignAtModulus).ker :=
      (congrArg (fun S : Subgroup Kˣ ↦ (α : Kˣ) ∈ S)
        (oneModSubgroup_inf_oneModSubgroupFinitePart 𝔪)).mp α.2
    exact h.2

theorem oneModSubgroupSequenceInclusion_injective (𝔪 : Modulus K) :
    Function.Injective (oneModSubgroupSequenceInclusion 𝔪) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : 𝔪.oneModSubgroupFinitePart ↦ x.val) h)

theorem oneModSubgroupSign_surjective (𝔪 : Modulus K) :
    Function.Surjective (oneModSubgroupSign 𝔪) := by
  classical
  intro z
  have hf : {p : HeightOneSpectrum (𝓞 K) | 0 < 𝔪.finiteExponent p}.Finite := by
    apply (Ideal.finite_factors (show 𝔪.finitePart ≠ 0 from 𝔪.finitePart_ne_bot)).subset
    intro p hp
    exact (Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_bot p.irreducible).mp
      (Nat.ne_of_gt hp)
  let e (p : HeightOneSpectrum (𝓞 K)) : ℤ := -(𝔪.finiteExponent p : ℤ)
  let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
    {x | Valued.v (x - 1) ≤ WithZero.exp (e p)}
  let A (v : InfinitePlace K) : Set v.Completion :=
    {x | x ≠ 0 ∧ ∀ hv : v ∈ 𝔪.realPlaces,
      if z ⟨v, hv⟩ = 1 then 0 < Completion.extensionEmbeddingOfIsReal hv.2 x
        else Completion.extensionEmbeddingOfIsReal hv.2 x < 0}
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
    exact hB.preimage (continuous_id.sub continuous_const)
  have hFn (p : HeightOneSpectrum (𝓞 K)) : (F p).Nonempty :=
    ⟨1, by simp [F, zero_le]⟩
  have hAo (v : InfinitePlace K) : IsOpen (A v) := by
    apply (isOpen_ne (x := (0 : v.Completion))).inter
    by_cases hv : v ∈ 𝔪.realPlaces
    · have hc := (Completion.isometry_extensionEmbeddingOfIsReal hv.2).continuous
      by_cases hz : z ⟨v, hv⟩ = 1
      · convert isOpen_lt continuous_const hc using 1
        · ext x
          exact ⟨fun h ↦ by simpa [hz] using h hv, fun h _ ↦ by simpa [hz] using h⟩
      · convert isOpen_lt hc continuous_const using 1
        · ext x
          exact ⟨fun h ↦ by simpa [hz] using h hv, fun h _ ↦ by simpa [hz] using h⟩
    · convert isOpen_univ (X := v.Completion) using 1
      ext x
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ h ↦ (hv h).elim⟩
  have hAn (v : InfinitePlace K) : (A v).Nonempty := by
    by_cases hv : v ∈ 𝔪.realPlaces
    · by_cases hz : z ⟨v, hv⟩ = 1
      · exact ⟨1, one_ne_zero, fun _ ↦ by simp [hz]⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun _ ↦ by simp [hz]⟩
    · exact ⟨1, one_ne_zero, fun h ↦ (hv h).elim⟩
  obtain ⟨a, haF, haA⟩ := exists_mixed_approx K hf.toFinset F A
    (fun p _ ↦ hFo p) (fun p _ ↦ hFn p) hAo hAn
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have ha0 : a ≠ 0 := fun h ↦ (haA v).1 (by rw [h, map_zero])
  let α := Units.mk0 a ha0
  have hα : α ∈ 𝔪.oneModSubgroupFinitePart := by
    refine (mem_oneModSubgroupFinitePart 𝔪).2 fun p hp ↦ ?_
    have h := haF p (hf.mem_toFinset.mpr hp)
    change Valued.v (algebraMap K (p.adicCompletion K) a - 1) ≤ _ at h
    rw [← map_one (algebraMap K (p.adicCompletion K)), ← map_sub] at h
    have hpVal : Valued.v (algebraMap K (p.adicCompletion K) (a - 1)) =
        p.valuation K (a - 1) := p.valuedAdicCompletion_eq_valuation' (a - 1)
    rw [hpVal] at h
    exact h
  refine ⟨⟨α, hα⟩, ?_⟩
  funext w
  rw [oneModSubgroupSign_apply]
  have hs := (haA w.1).2 w.2
  change (if z w = 1 then 0 < Completion.extensionEmbeddingOfIsReal w.2.2
      (↑((WithAbs.equiv w.1.1).symm a) : w.1.Completion)
    else Completion.extensionEmbeddingOfIsReal w.2.2
      (↑((WithAbs.equiv w.1.1).symm a) : w.1.Completion) < 0) at hs
  rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv w.1.1).apply_symm_apply] at hs
  by_cases hz : z w = 1
  · rw [hz]
    exact (unitSignAt_eq_one_iff K α ⟨w.1, w.2.2⟩).2 (by simpa [hz, α] using hs)
  · have hneg : w.1.embedding_of_isReal w.2.2 (α : K) < 0 := by simpa [hz, α] using hs
    rw [unitSignAt, if_neg hneg.not_gt]
    have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    exact ((hcases (z w)).resolve_left hz).symm

end Modulus

end NumberField
