/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

noncomputable section

universe u

open IsDedekindDomain

namespace NumberField

structure PadicEmbedding (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact (Nat.Prime p)]
    (𝔭 : HeightOneSpectrum (𝓞 K)) [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))] where

  algebra : Algebra ℚ_[p] (𝔭.adicCompletion K)

  scalarTower : letI := algebra
    IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K)

  finiteDimensional : letI := algebra
    FiniteDimensional ℚ_[p] (𝔭.adicCompletion K)

  embedding : letI := algebra
    𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p

def PadicEmbedding.ofAlgebra (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact (Nat.Prime p)]
    (𝔭 : HeightOneSpectrum (𝓞 K)) [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (alg : Algebra ℚ_[p] (𝔭.adicCompletion K)) :
    -- Local instance justification (noncanonical choice): the dependent arguments below are
    -- relative to the explicitly passed algebra `alg`, not to an ambient inferred instance.
    letI := alg
    IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K) →
      FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) →
        (𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) → PadicEmbedding K p 𝔭 :=
  fun scalarTower finiteDimensional embedding ↦
  { algebra := alg, scalarTower := scalarTower, finiteDimensional := finiteDimensional
    embedding := embedding }

@[reducible] def PadicEmbedding.algebraOf (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) : Algebra ℚ_[p] (𝔭.adicCompletion K) :=
  h.algebra

theorem PadicEmbedding.ofAlgebra_algebraOf (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (alg : Algebra ℚ_[p] (𝔭.adicCompletion K)) :
    -- Local instance justification (noncanonical choice): these are the inputs of `ofAlgebra`
    -- relative to the explicitly passed algebra `alg`.
    letI := alg
    ∀ (scalarTower : IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K))
      (finiteDimensional : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K))
      (embedding : 𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p),
      PadicEmbedding.algebraOf K p 𝔭
          (PadicEmbedding.ofAlgebra K p 𝔭 alg scalarTower finiteDimensional embedding) = alg :=
  fun _ _ _ ↦
  rfl

def PadicEmbedding.embeddingOf (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) :
    letI := PadicEmbedding.algebraOf K p 𝔭 h
    𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p :=
  h.embedding

theorem PadicEmbedding.isScalarTower_apply (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) (alg : Algebra ℚ_[p] (𝔭.adicCompletion K))
    (halg : alg = PadicEmbedding.algebraOf K p 𝔭 h) :
    -- Local instance justification (noncanonical choice): the conclusion is read relative to the
    -- explicitly passed algebra `alg`, which may differ syntactically from `algebraOf h`.
    letI := alg
    IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K) :=
  halg ▸ h.scalarTower

theorem PadicEmbedding.finiteDimensional_apply (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) (alg : Algebra ℚ_[p] (𝔭.adicCompletion K))
    (halg : alg = PadicEmbedding.algebraOf K p 𝔭 h) :
    -- Local instance justification (noncanonical choice): the conclusion is read relative to the
    -- explicitly passed algebra `alg`, which may differ syntactically from `algebraOf h`.
    letI := alg
    FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
  halg ▸ h.finiteDimensional

theorem PadicEmbedding.exists_embedding_apply (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) (alg : Algebra ℚ_[p] (𝔭.adicCompletion K))
    (halg : alg = PadicEmbedding.algebraOf K p 𝔭 h) :
    -- Local instance justification (noncanonical choice): the conclusion is read relative to the
    -- explicitly passed algebra `alg`, which may differ syntactically from `algebraOf h`.
    letI := alg
    Nonempty (𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) :=
  halg ▸ ⟨h.embedding⟩

theorem PadicEmbedding.isScalarTower (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) :
    letI := PadicEmbedding.algebraOf K p 𝔭 h
    IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K) :=
  PadicEmbedding.isScalarTower_apply K p 𝔭 h (PadicEmbedding.algebraOf K p 𝔭 h) rfl

theorem PadicEmbedding.finiteDimensional_of (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) :
    letI := PadicEmbedding.algebraOf K p 𝔭 h
    FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
  PadicEmbedding.finiteDimensional_apply K p 𝔭 h (PadicEmbedding.algebraOf K p 𝔭 h) rfl

theorem PadicEmbedding.exists_embedding (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) :
    letI := PadicEmbedding.algebraOf K p 𝔭 h
    Nonempty (𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) :=
  ⟨PadicEmbedding.embeddingOf K p 𝔭 h⟩

theorem PadicEmbedding.spec (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact (Nat.Prime p)] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔭.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))]
    (h : PadicEmbedding K p 𝔭) :
    letI := PadicEmbedding.algebraOf K p 𝔭 h
    IsScalarTower ℚ ℚ_[p] (𝔭.adicCompletion K) ∧
      FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) ∧
        Nonempty (𝔭.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) :=
  ⟨PadicEmbedding.isScalarTower K p 𝔭 h, PadicEmbedding.finiteDimensional_of K p 𝔭 h,
    PadicEmbedding.exists_embedding K p 𝔭 h⟩

end NumberField
