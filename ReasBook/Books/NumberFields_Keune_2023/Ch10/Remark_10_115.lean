/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Remark_10_115_Completion

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

open NumberField

namespace NumberField.HeightOneSpectrum

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsFractionRing (𝓞 L) L]

noncomputable def adicCompletionMap (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [Nonempty (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    (𝔭.adicCompletion K ⊗[K] L) →ₐ[𝔭.adicCompletion K]
      (∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L) :=
  NumberField.HeightOneSpectrum.adicCompletionCompletionMap K L 𝔭

theorem adicCompletionMap_tmul (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [Nonempty (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭, IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (α : 𝔭.adicCompletion K) (β : L) (𝔮 : completionPrimesAbove K L 𝔭) :
    adicCompletionMap K L 𝔭 (α ⊗ₜ[K] β) 𝔮 =
      algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) α *
        algebraMap L (𝔮.1.adicCompletion L) β :=
  rfl

open IsDedekindDomain in
/-- The nonzero prime ideals of the integral closure above the chosen prime. -/
abbrev primesAboveDedekind {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (p : HeightOneSpectrum R) :=
  {q : HeightOneSpectrum S // q.asIdeal.LiesOver p.asIdeal}

open IsDedekindDomain in
/-- The tensor-product comparison map for a general Dedekind domain and its integral closure. -/
noncomputable def adicCompletionMapDedekind
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (𝔭 : HeightOneSpectrum R)
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    (𝔭.adicCompletion K ⊗[K] L) →ₐ[𝔭.adicCompletion K]
      (∀ 𝔮 : primesAboveDedekind S 𝔭, 𝔮.1.adicCompletion L) :=
  AlgHom.pi fun 𝔮 ↦
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.1.adicCompletion L))
      (IsScalarTower.toAlgHom K L (𝔮.1.adicCompletion L)) (fun _ _ ↦ Commute.all _ _)

end NumberField.HeightOneSpectrum
