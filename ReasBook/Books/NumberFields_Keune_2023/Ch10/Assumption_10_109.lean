/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section

open scoped NNReal NumberField
open IsDedekindDomain WithZero

universe u

namespace NumberField.HeightOneSpectrum

theorem exists_injective_adicCompletionMap {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) [𝔮.asIdeal.LiesOver 𝔭.asIdeal] :
    ∃ φ : 𝔭.adicCompletion K →+* 𝔮.adicCompletion L,
      Function.Injective φ ∧ Continuous φ ∧
        ∀ α : K,
          φ (algebraMap K (𝔭.adicCompletion K) α) =
            algebraMap L (𝔮.adicCompletion L) (algebraMap K L α) := by
  let f := algebraMap (WithVal (𝔭.valuation K)) (WithVal (𝔮.valuation L))
  have hf : UniformContinuous f := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L 𝔭 𝔮
  let g := (HeightOneSpectrum.adicCompletion.equiv L 𝔮).symm.toRingHom.comp <|
    (UniformSpace.Completion.mapRingHom f hf.continuous).comp
      (HeightOneSpectrum.adicCompletion.equiv K 𝔭).toRingHom
  have hc : Continuous g := (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L 𝔮).comp
    (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion K 𝔭))
  refine ⟨g, g.injective, hc, fun a ↦ ?_⟩
  apply (HeightOneSpectrum.adicCompletion.equiv L 𝔮).injective
  change UniformSpace.Completion.map f ((WithVal.equiv (𝔭.valuation K)).symm a :
    UniformSpace.Completion (WithVal (𝔭.valuation K))) = _
  exact UniformSpace.Completion.map_coe hf _

end NumberField.HeightOneSpectrum
