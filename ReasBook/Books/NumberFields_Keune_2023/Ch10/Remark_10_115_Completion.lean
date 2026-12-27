/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_57_CompletionProduct
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

open NumberField

namespace NumberField.HeightOneSpectrum

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsFractionRing (𝓞 L) L]

noncomputable def adicCompletionCompletionMap (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    (𝔭.adicCompletion K ⊗[K] L) →ₐ[𝔭.adicCompletion K]
      (∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L) :=
  AlgHom.pi fun 𝔮 ↦
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.1.adicCompletion L))
      (IsScalarTower.toAlgHom K L (𝔮.1.adicCompletion L)) (fun _ _ ↦ Commute.all _ _)

/-- The defining formula of `ψ_𝔭` on pure tensors: for `α : K_𝔭` and `β : L`, the `𝔮`-component of
`ψ_𝔭 (α ⊗ β)` is `αβ`, i.e. the product of the two `algebraMap`s
`algebraMap K_𝔭 L_𝔮 α * algebraMap L L_𝔮 β`. -/
theorem adicCompletionCompletionMap_tmul (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [Nonempty (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (α : 𝔭.adicCompletion K) (β : L)
    (𝔮 : completionPrimesAbove K L 𝔭) :
    adicCompletionCompletionMap K L 𝔭 (α ⊗ₜ[K] β) 𝔮 =
      algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) α *
        algebraMap L (𝔮.1.adicCompletion L) β :=
  rfl

/-- The `𝔮`-component of `ψ_𝔭` as an `AlgHom` out of `K_𝔭 ⊗_K L`: extracting the `𝔮`-coordinate
of the product map gives the `K_𝔭`-algebra map `K_𝔭 ⊗_K L → L_𝔮` induced by the scalar action and
the embedding `L → L_𝔮`. -/
theorem adicCompletionCompletionMap_component (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [Nonempty (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (𝔮 : completionPrimesAbove K L 𝔭) :
    AlgHom.comp
      (A := 𝔭.adicCompletion K ⊗[K] L) (B := ∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L)
      (C := 𝔮.1.adicCompletion L)
      (Pi.evalAlgHom (𝔭.adicCompletion K)
        (fun 𝔮 : completionPrimesAbove K L 𝔭 ↦ 𝔮.1.adicCompletion L) 𝔮)
      (adicCompletionCompletionMap K L 𝔭) =
      Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.1.adicCompletion L))
        (IsScalarTower.toAlgHom K L (𝔮.1.adicCompletion L)) (fun _ _ ↦ Commute.all _ _) :=
  rfl

/-- Uniqueness: any `K_𝔭`-algebra homomorphism `K_𝔭 ⊗_K L → ∏_{𝔮 | 𝔭S} L_𝔮` whose `𝔮`-component
sends `α ⊗ β` to `algebraMap K_𝔭 L_𝔮 α * algebraMap L L_𝔮 β` is `ψ_𝔭`. -/
theorem adicCompletionCompletionMap_unique (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [Nonempty (completionPrimesAbove K L 𝔭)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (φ : (𝔭.adicCompletion K ⊗[K] L) →ₐ[𝔭.adicCompletion K]
      (∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L))
    (hφ : ∀ (α : 𝔭.adicCompletion K) (β : L)
      (𝔮 : completionPrimesAbove K L 𝔭),
      φ (α ⊗ₜ[K] β) 𝔮 =
        algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) α *
          algebraMap L (𝔮.1.adicCompletion L) β) :
    φ = adicCompletionCompletionMap K L 𝔭 :=
  by
    apply Algebra.TensorProduct.ext'
    intro α β
    funext q
    exact hφ _ _ _

end NumberField.HeightOneSpectrum
