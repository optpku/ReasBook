/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

open scoped NumberField

universe u

namespace Padic

structure NumberFieldRealization (p : ℕ) [Fact p.Prime] (F : Type u)
    [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] : Type (u + 1) where
  /-- A number field whose completion realizes `F`. -/
  K : Type u
  /-- The field structure on the carrier. -/
  [field : Field K]
  /-- The carrier is finite over the rationals. -/
  [isNumberField : NumberField K]
  /-- The prime used for completion. -/
  prime : IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  /-- The prime of the number field lies over `(p)`. -/
  liesOver : prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
  /-- The base p-adic field acts on the completion. -/
  [completionAlgebra : Algebra ℚ_[p] (prime.adicCompletion K)]
  /-- The p-adic algebra extends the canonical rational algebra. -/
  [completionTower : IsScalarTower ℚ ℚ_[p] (prime.adicCompletion K)]
  /-- The scalar action agrees with the completion topology. -/
  [completionContinuousSMul : ContinuousSMul ℚ_[p] (prime.adicCompletion K)]
  /-- The completion is isomorphic to `F` over `ℚ_[p]`. -/
  equiv : prime.adicCompletion K ≃ₐ[ℚ_[p]] F

end Padic
