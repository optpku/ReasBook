/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_9_ShamirSharing

/-!
# Definition 8.3.9: the share `Y s` and the officer packet `(s, Y s)`

The source-facing surface of Definition 8.3.9 over the reusable owners in
`Ch8/Definition_8_3_9_ShamirSharing.lean`. For a prime `p`, an injective encoding
`C : Shamir.Encoding U p`, randomizers `H : Fin k → Ω → ZMod p`, a secret `Z : Ω → U`, a finite
point set `S : Finset (ZMod p)` and an officer's point `s : Shamir.ShareView C S`, the officer's
share is

`Y s = H 0 + H 1 * s + ⋯ + H (k - 1) * s ^ (k - 1) + σ (Z) * s ^ k`

and the officer receives `(s, Y s)`. The side conditions `p ≥ ℓ` and `S.card = ℓ` constrain the
choice of `S` and are supplied by consumers; the uniform and mutual-independence laws of
`H 0, …, H (k - 1), Z` appear as hypotheses of `officerShare_hasLaw`.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

namespace Shamir

universe u v w

variable {Ω : Type u} {U : Type w} {k : ℕ} {p : ℕ} [Fact p.Prime]

/-- Definition 8.3.9: for `s : Shamir.ShareView C S`, the officer's secret share `Y s`, i.e. the
random variable `ω ↦ H 0 ω + H 1 ω * s + ⋯ + H (k - 1) ω * s ^ (k - 1) + σ (Z ω) * s ^ k`. -/
noncomputable def officerShare (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) : Ω → ZMod p :=
  shareAt C H Z S s

/-- Formula companion of Definition 8.3.9: the officer's share is the source's displayed
polynomial evaluation
`Y s = ∑ i : Fin k, H i * s ^ i + σ (Z) * s ^ k`. -/
theorem officerShare_eval (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) (ω : Ω) :
    officerShare C H Z S s ω =
      (∑ i : Fin k, H i ω * s.val ^ (i : ℕ)) + C (Z ω) * s.val ^ k := sorry

/-- Definition 8.3.9: the officer's secret share `Y s` together with the public value `s`, as the
source's "an officer gets the secret share `Y s` along with the public value `s`". -/
noncomputable def officerPacket (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) : Ω → ShareWithPublicValue C S :=
  shareWithPublicValue C H Z S s

/-- Projection companion of Definition 8.3.9: the officer's packet is the pair
`(s, Y s)` of the public value and the share. -/
theorem officerPacket_apply (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) (ω : Ω) :
    officerPacket C H Z S s ω = (s, officerShare C H Z S s ω) := sorry

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]

/-- Definition 8.3.9: if the randomizers `H i` are uniformly distributed on `ZMod p` and the
family `H 0, …, H (k - 1), Z` is mutually independent, then the officer's share `Y s` is uniformly
distributed on `ZMod p`. -/
theorem officerShare_hasLaw (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (s : ShareView C S) (hk : 0 < k)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (officerShare C H Z S s) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure := sorry

end Shamir

end ProbabilityTheory
