/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

universe u

open IsDedekindDomain

namespace NumberField

variable (K : Type u) [Field K] (L : Type u) [Field L] [NumberField L] [Algebra K L]

def completionPrimesAbove (p : HeightOneSpectrum (𝓞 K)) : Set (HeightOneSpectrum (𝓞 L)) :=
  {q | q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)}

def completionProduct (p : HeightOneSpectrum (𝓞 K)) : Type u :=
  ∀ q : {q : HeightOneSpectrum (𝓞 L) // q ∈ completionPrimesAbove K L p},
    (q : HeightOneSpectrum (𝓞 L)).adicCompletion L

omit [NumberField L] in
/-- Membership normal form for the index set `{𝔮 ∣ 𝔭}` of `L_𝔭 = ∏_{𝔮 ∣ 𝔭} L_𝔮`: a prime `q` of
`L` lies over `𝔭` exactly when its ideal belongs to `p.asIdeal.primesOver (𝓞 L)`. -/
theorem completionPrimesAbove_mem (p : HeightOneSpectrum (𝓞 K))
    (q : HeightOneSpectrum (𝓞 L)) :
    q ∈ completionPrimesAbove K L p ↔ q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) :=
  Iff.rfl

/-- The completion product `L_𝔭` is the dependent product type `∀ q, L_𝔮` of the completions of `L`
at the primes `𝔮` of `L` above `𝔭`. -/
theorem completionProduct_def (p : HeightOneSpectrum (𝓞 K)) :
    completionProduct K L p =
      (∀ q : {q : HeightOneSpectrum (𝓞 L) // q ∈ completionPrimesAbove K L p},
        (q : HeightOneSpectrum (𝓞 L)).adicCompletion L) := rfl

/-- The projection of `L_𝔭` to its completion factor `L_𝔮` at the prime `𝔮` of `L` above `𝔭`. -/
def completionProduct.eval (p : HeightOneSpectrum (𝓞 K)) (x : completionProduct K L p)
    (q : {q : HeightOneSpectrum (𝓞 L) // q ∈ completionPrimesAbove K L p}) :
    (q : HeightOneSpectrum (𝓞 L)).adicCompletion L := x q

/-- The projection `NumberField.completionProduct.eval` of `L_𝔭` to its `𝔮`-component is the
`𝔮`-component of the tuple. -/
theorem completionProduct.eval_apply (p : HeightOneSpectrum (𝓞 K)) (x : completionProduct K L p)
    (q : {q : HeightOneSpectrum (𝓞 L) // q ∈ completionPrimesAbove K L p}) :
    completionProduct.eval K L p x q = x q := rfl

end NumberField
