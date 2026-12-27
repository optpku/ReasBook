/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.CompletionIntegerBasics
public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Uniformizer

@[expose] public noncomputable section
universe u
open scoped WithZero NumberField
open IsDedekindDomain
namespace NumberField.NFResiduePower
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K}

open IsLocalRing Ramification
open LocalField.NFTame
local notation "𝒜" p => HeightOneSpectrum.adicCompletionIntegers K p

lemma reduce_zero (p : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    residue (𝒜 p) (algebraMap (𝓞 K) (𝒜 p) a) = 0 ↔ a ∈ p.asIdeal := by
  let V : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
  change Ideal.Quotient.mk (maximalIdeal (𝒜 p)) _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine (Valuation.mem_maximalIdeal_iff _ V).trans ?_
  change V (algebraMap (𝓞 K) (p.adicCompletion K) a) < 1 ↔ _
  rw [completionIntegerValuation p,p.intValuation_lt_one_iff_mem]

lemma reduce_exponent (p : HeightOneSpectrum (𝓞 K)) (a b : 𝓞 K) (d : ℕ)
    (he : Ideal.Quotient.mk p.asIdeal a = Ideal.Quotient.mk p.asIdeal b ^ d) :
    residue (𝒜 p) (algebraMap (𝓞 K) (𝒜 p) a) =
      residue (𝒜 p) (algebraMap (𝓞 K) (𝒜 p) b) ^ d := by
  rw [← map_pow,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem] at he
  rw [← map_pow,← map_pow,← sub_eq_zero,← map_sub,← map_sub]
  exact (reduce_zero p _).mpr he

lemma integer_order (p : HeightOneSpectrum (𝓞 K))
    [ValuativeRel (p.adicCompletion K)] [IsNonarchimedeanLocalField (p.adicCompletion K)]
    [(Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).Compatible]
    (a : (p.adicCompletion K)ˣ) (β : 𝓞 K)
    (ha : (a : p.adicCompletion K) = algebraMap (𝓞 K) (p.adicCompletion K) β) :
    LocalField.valuation (p.adicCompletion K) a =
      ((-WithZero.log (p.intValuation β)).toNat : ℤ) := by
  let F := p.adicCompletion K
  let v : Valuation F ℤᵐ⁰ := Valued.v
  obtain ⟨π,hπ⟩ := LocalField.NFArtin.uniformizer F
  have hv : Function.Surjective v := p.valuedAdicCompletion_surjective K
  obtain ⟨u,hu⟩ := unit_part v π (uniformizer_value v hv π hπ) a
  have hu0 : LocalField.valuation F (u:Fˣ) = 0 := by
    rw [LocalField.valuation_eq_zero_iff, Valuation.mem_unitGroup_iff]
    exact (ValuativeRel.isEquiv v (ValuativeRel.valuation F)).eq_one_iff_eq_one.mp
      ((Valuation.mem_unitGroup_iff F v _).mp u.property)
  have hvβ : v (a:F) = p.intValuation β := by rw [ha]; exact completionIntegerValuation p β
  have hz : p.intValuation β ≠ 0 := hvβ ▸ (v.ne_zero_iff).mpr a.ne_zero
  have hle := (WithZero.log_le_log hz one_ne_zero).mpr (p.intValuation_le_one β)
  rw [WithZero.log_one] at hle
  rw [hu,LocalField.valuation_mul,LocalField.NFArtin.valuation_zpow,hπ,hvβ,mul_one] at hu0
  change LocalField.valuation F a = _
  omega

end NumberField.NFResiduePower
