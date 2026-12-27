/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_FixedModel
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Algebra.Ultra

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
lemma realize {F E : Type u} [Field F] [Field E] [CharZero F] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    (l : ℕ) [Fact l.Prime] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F] :
    ∃ (K L : Type u) (fK : Field K) (fL : Field L),
      letI := fK
      letI := fL
      ∃ (nK : NumberField K) (nL : NumberField L) (aKL : Algebra K L),
        letI := nK
        letI := nL
        letI := aKL
        IsGalois K L ∧
          ∃ (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)),
            q.asIdeal.LiesOver p.asIdeal ∧
            ∃ (eF : p.adicCompletion K ≃+* F) (eE : q.adicCompletion L ≃+* E)
              (eG : Gal(E/F) ≃* Gal(L/K)),
              (∀ x : K, eE (algebraMap L (q.adicCompletion L) (algebraMap K L x)) =
                algebraMap F E (eF (algebraMap K (p.adicCompletion K) x))) ∧
              ∀ (σ : Gal(E/F)) (x : L),
                σ (eE (algebraMap L (q.adicCompletion L) x)) =
                  eE (algebraMap L (q.adicCompletion L) (eG σ x)) := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  letI : Algebra ℚ_[l] E := ((algebraMap F E).comp (algebraMap ℚ_[l] F)).toAlgebra
  letI : IsScalarTower ℚ_[l] F E := .of_algebraMap_eq' rfl
  letI : FiniteDimensional ℚ_[l] E := .trans ℚ_[l] F E
  letI : NormedField F := spectralNorm.normedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra ℚ_[l] F
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : CompleteSpace F := FiniteDimensional.complete ℚ_[l] F
  letI : NormedField E := spectralNorm.normedField ℚ_[l] E
  letI : NormedAlgebra ℚ_[l] E := spectralNorm.normedAlgebra ℚ_[l] E
  letI : NormedAlgebra F E := spectralNorm.normedAlgebra' ℚ_[l] F E
  letI : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : CompleteSpace E := FiniteDimensional.complete ℚ_[l] E
  obtain ⟨a,ha,hat⟩ := algebraic_generator l F
  obtain ⟨b,hb,hbt⟩ := algebraic_generator l E
  obtain ⟨L,hfin,ha',hb',h⟩ := orbit_field ha hb
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  obtain ⟨K,f,eG,hg,hfa,hf,hσ⟩ := fixed_model L h (act_injective L h hb' hbt) ha'
  obtain ⟨q,eE,_,heE,hq⟩ := complete_at L.val hbt (show b ∈ L.val.fieldRange from ⟨⟨_,hb'⟩,rfl⟩)
  obtain ⟨r,eF,_,heF,hr⟩ := complete_at f hat hfa
  have ho : q.asIdeal.LiesOver r.asIdeal := by
    rw [Ideal.liesOver_iff]
    ext x
    rw [Ideal.mem_comap,hr,hq]
    change ‖f (x : K)‖ < 1 ↔ ‖L.val (algebraMap K L (x : K))‖ < 1
    rw [← hf,norm_algebraMap']
  refine ⟨K,L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hg,r,q,ho,eF,eE,eG,?_,?_⟩
  · intro x
    rw [heE,heF,hf]
  · intro σ x
    rw [heE,heE,hσ]

end LocalField.NFGlobalize
