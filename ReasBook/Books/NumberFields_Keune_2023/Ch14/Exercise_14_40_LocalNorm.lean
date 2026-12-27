/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_14_InfiniteLocalNorm
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

def IsLocalNormAt {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal] [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] (a : Kˣ) : Prop :=
  Units.map (algebraMap K (𝔭.adicCompletion K)) a ∈
    Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L)

def IsLocalNormAtEveryFinitePrime (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (a : Kˣ) : Prop :=
  ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal] [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)], IsLocalNormAt 𝔭 𝔮 a

def IsLocalNormAtEveryInfinitePlace (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (a : Kˣ) : Prop :=
  ∀ (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1],
    Units.map (algebraMap K (v.Completion)) a ∈
      InfinitePlace.localNormSubgroup v w

def IsLocalNormEverywhere (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (a : Kˣ) : Prop :=
  IsLocalNormAtEveryFinitePrime K L a ∧ IsLocalNormAtEveryInfinitePlace K L a

def HasseNormPrinciple (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ a : Kˣ, IsLocalNormEverywhere K L a → a ∈ normUnitsSubgroup K L

end NumberField
