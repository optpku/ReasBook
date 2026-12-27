/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_RealizeModel
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Lemma 16.3 · Keune, *Number Fields* -/

@[expose] public section

open NumberField IsDedekindDomain

universe u

namespace LocalField

theorem exists_numberField_completion_of_isGalois
    (F E : Type u) [Field F] [Field E] [CharZero F] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] :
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
  obtain ⟨p,hp,a,_,fd⟩ := NFGlobalize.padic F
  exact NFGlobalize.realize (F := F) (E := E) p

end LocalField
