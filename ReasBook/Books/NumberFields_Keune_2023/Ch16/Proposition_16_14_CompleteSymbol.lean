/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_CompareSymbol
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Algebra.Ultra

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize
variable {F : Type u} {E : Type v} [NormedField F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] {l : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] F] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] F E]
variable {K L : Type v} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

open Modulus
set_option maxHeartbeats 2000000 in
/-- Compare a global symbol with the local norm condition on an arbitrary
chosen subextension by completing its own number field model. -/
lemma complete_symbol [FiniteDimensional F E] (f : K →ₐ[ℚ] F) (j : L →ₐ[ℚ] E)
    (hf : ∀ x : K, algebraMap F E (f x) = j (algebraMap K L x))
    (b : E) (hb : b ∈ j.fieldRange) (ht : ℚ_[l]⟮b⟯ = ⊤)
    (p : HeightOneSpectrum (𝓞 K)) (eF : p.adicCompletion K ≃+* F)
    (hi : IsUniformInducing eF)
    (heF : ∀ x : K, eF (algebraMap K (p.adicCompletion K) x) = f x)
    (hp : ∀ x : 𝓞 K, x ∈ p.asIdeal ↔ ‖f (x : K)‖ < 1)
    (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    θ.ker.index = finrank F E ∧
      ∀ x, θ x = 1 ↔ Units.mapEquiv eF.toMulEquiv x ∈ Algebra.normGroup F E := by
  letI : FiniteDimensional ℚ_[l] E := .trans ℚ_[l] F E
  letI : NormedField E := spectralNorm.normedField ℚ_[l] E
  letI : NormedAlgebra ℚ_[l] E := spectralNorm.normedAlgebra ℚ_[l] E
  letI : NormedAlgebra F E := spectralNorm.normedAlgebra' ℚ_[l] F E
  letI : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : CompleteSpace E := FiniteDimensional.complete ℚ_[l] E
  obtain ⟨q,eE,hj,heE,hq⟩ := complete_at j ht hb
  have ho : q.asIdeal.LiesOver p.asIdeal := by
    rw [Ideal.liesOver_iff]
    ext x
    rw [Ideal.mem_comap,hp,hq]
    change ‖f (x : K)‖ < 1 ↔ ‖j (algebraMap K L (x : K))‖ < 1
    rw [← hf,norm_algebraMap']
  exact compare_symbol p q eF eE hi hj (fun x => by rw [heF,heE,hf]) θ hθ

lemma surjective_symbol [FiniteDimensional F E] [IsAbelianGalois F E]
    (e : Gal(E/F) ≃* Gal(L/K)) (p : HeightOneSpectrum (𝓞 K))
    (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hc : θ.ker.index = finrank F E) :
    Function.Surjective θ := by
  rw [Subgroup.index_ker,← IsGalois.card_aut_eq_finrank,Nat.card_congr e.toEquiv] at hc
  have hs := (θ.range.subtype_injective.bijective_of_nat_card_le hc.ge).surjective
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact x.property

end LocalField.NFNormOrder
