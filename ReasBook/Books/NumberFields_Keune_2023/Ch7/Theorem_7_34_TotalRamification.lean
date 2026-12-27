/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing

public section

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
variable [Algebra.IsAlgebraic R L]
variable [IsIntegralClosure S R L]

def TotallyRamified (𝔭 : Ideal R) (S : Type x) [CommRing S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [Algebra.IsAlgebraic R L] [IsIntegralClosure S R L] : Prop :=
  ∀ 𝔮 ∈ 𝔭.primesOver S, 𝔮.ramificationIdx R = Module.finrank K L

/-- Specification of `Ideal.TotallyRamified`: total ramification says exactly that every prime
`𝔮` of `S` above `𝔭` has ramification index `[L : K]`. -/
theorem TotallyRamified.spec {𝔭 : Ideal R} (h : TotallyRamified (K := K) (L := L) 𝔭 S) :
    ∀ 𝔮 ∈ 𝔭.primesOver S, 𝔮.ramificationIdx R = Module.finrank K L := h

/-- Construct total ramification from the ramification index at every prime above the base. -/
theorem TotallyRamified.of_spec {𝔭 : Ideal R}
    (h : ∀ 𝔮 ∈ 𝔭.primesOver S, 𝔮.ramificationIdx R = Module.finrank K L) :
    TotallyRamified (K := K) (L := L) 𝔭 S := h

end Ideal
