/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_9_ShamirSharing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Example 8.3.13 (source Example 8.28): a `(k + 1)`-out-of-`ℓ` threshold Shamir scheme

The finite sample space `Ω` carries a PMF `P`, the secret `Z : Ω → U` takes values in a finite
`U`, `p` is prime with `p ≥ ℓ`, and `σ = C : U → ZMod p` is injective (unnormalized, as in the
source). The randomizers `H 0, …, H (k - 1)` are uniform on `ZMod p` and mutually independent of
`Z`. For a chosen set `S` of `ℓ` points with `ℓ ≥ k + 1` the share of `s ∈ S` is the existing
`Shamir.shareAt C H Z S s`, written out as the source's `Y s`.

The protocol layer of the example is

* `thresholdShare`, the family `i ↦ Y (τ i)` of shares of a chosen coalition;
* `recoverSecret`, the Lagrange leading-coefficient formula
  `∑ i, y i / ∏ j ≠ i, (s i - s j)` that recovers `σ (Z)`;
* `recoverSecret_eq`: any `k + 1` officers reconstruct `σ (Z)`;
* `splitShare_hasLaw` and `splitShare_iIndep_secret`: the shares of any `k` officers are jointly
  uniform, and `Z` together with those `k` coalition shares is mutually independent, i.e. no
  coalition of `k` officers learns anything about the launch code;
* `splitShare_jointLaw_biInter`, the finite-event form of the same statement;
* `degenerate_two_share`: for `k = 1`, `ℓ = 2` and `S = {0, 1}` the construction degenerates to
  Example 8.26 with shares `H 0` and `H 0 + σ (Z)`.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

namespace Shamir

universe u v w

variable {Ω : Type u} {U : Type w} {p : ℕ} [Fact p.Prime]

variable {k : ℕ} (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]

/-- The coalition share vector of Example 8.3.13: the shares `Y (τ 0), …, Y (τ n)` of the
officers indexed by a point family `τ`, with the share `Y s` given by the existing
`shareAt C H Z S s`. The family `τ` is expected to consist of distinct points of `S`; the result
is the sample-first vector `ω ↦ (i ↦ Y (τ i) ω)`. -/
noncomputable def thresholdShare (S : Finset (ZMod p)) {ι : Type v} (τ : ι → ShareView C S) :
    Ω → ι → ZMod p :=
  fun ω i ↦ shareAt C H Z S (τ i) ω

/-- The `k`-coalition share family `i ↦ Y (τ i)` with index type `Fin k` and codomain `ZMod p`
pinned, so that the independence and uniform-law statements of Example 8.3.13 apply to the exact
concrete share family of the coalition. -/
noncomputable def secretSharesOfCoalition (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) {S : Finset (ZMod p)} (τ : Fin k → ShareView C S) : Fin k → Ω → ZMod p :=
  fun i ω ↦ shareAt C H Z S (τ i) ω

/-- Basic application companion of `thresholdShare`: the `i`-th coordinate of the coalition share
vector is the share `Y (τ i)`. -/
theorem thresholdShare_apply (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    {ι : Type v} {S : Finset (ZMod p)} (τ : ι → ShareView C S) (ω : Ω) (i : ι) :
    thresholdShare C H Z S τ ω i = shareAt C H Z S (τ i) ω := sorry

/-- The Lagrange reconstruction of Example 8.3.13: from the `k + 1` share values `y i` at the
points `T i`, the formula `∑ i, y i / ∏ j ≠ i, (T i - T j)` returns the encoded secret
`σ (Z)`, the coefficient of `X ^ k` in the share polynomial. -/
noncomputable def recoverSecret (T : Fin (k + 1) → ZMod p) (y : Fin (k + 1) → ZMod p) :
    ZMod p :=
  ∑ i : Fin (k + 1), y i * (∏ j ∈ Finset.univ.erase i, (T i - T j))⁻¹

/-- Example 8.3.13, reconstruction: any coalition of `k + 1` officers with distinct points
`T i ∈ S` reconstructs the encoded launch code `σ (Z)` from the displayed Lagrange formula
applied to their shares. -/
theorem recoverSecret_eq {ℓ : ℕ} (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (hS : S.card = ℓ) (hp : ℓ ≤ p) (hk : 0 < k) (hℓ : k + 1 ≤ ℓ)
    (T : Fin (k + 1) → ZMod p) (hT : ∀ i, T i ∈ S) (hT_inj : Function.Injective T) (ω : Ω) :
    recoverSecret T (thresholdShare C H Z S (fun i ↦ ⟨T i, hT i⟩) ω) = C (Z ω) := sorry

/-- Example 8.3.13, uniform law: for `k` distinct officers of the chosen set `S`, the coalition
share vector is jointly uniformly distributed over `(ZMod p) ^ k`. -/
theorem splitShare_hasLaw (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (τ : Fin k → ShareView C S)
    (hτ_inj : Function.Injective fun i ↦ (τ i).val)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (thresholdShare C H Z S τ) (Measure.pi fun _ : Fin k ↦
      (PMF.uniformOfFintype (ZMod p)).toMeasure) P.toMeasure := sorry

/-- Example 8.3.13, security: for `k` distinct officers, `σ (Z)` together with the shares
`Y (τ 0), …, Y (τ (k - 1))` is a mutually independent family, so the coalition learns nothing
about the launch code beyond its a priori law. -/
theorem splitShare_iIndep_secret (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (τ : Fin k → ShareView C S)
    (hτ_inj : Function.Injective fun i ↦ (τ i).val)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    iIndepFun
        (fun j : Option (Fin k) ↦
          (j.elim (fun ω ↦ C (Z ω)) (fun i ω ↦ thresholdShare C H Z S τ ω i) : Ω → ZMod p))
        P.toMeasure := sorry

/-- Example 8.3.13, coalition independence: the shares of `k` distinct officers are themselves
mutually independent. -/
theorem splitShare_iIndep (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (τ : Fin k → ShareView C S)
    (hτ_inj : Function.Injective fun i ↦ (τ i).val)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    iIndepFun (secretSharesOfCoalition C H Z τ) P.toMeasure := sorry

/-- Example 8.3.13, finite-event security form: for every nonempty finite set `J` of coalition
members and share values `ys`, the event that the officers of `J` see `ys` and the secret is `z`
has the product probability of the uniformly distributed share events and the event `Z = z`. -/
theorem splitShare_jointLaw_biInter (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (τ : Fin k → ShareView C S)
    (hτ_inj : Function.Injective fun i ↦ (τ i).val)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure)
    (J : Finset (Fin k)) (hJ : J.Nonempty) (ys : Fin k → ZMod p) (z : U) :
    P.toMeasure
        ((⋂ j ∈ J, (fun ω ↦ thresholdShare C H Z S τ ω j) ⁻¹' {ys j}) ∩ Z ⁻¹' {z}) =
      (∏ _j ∈ J, (PMF.uniformOfFintype (ZMod p)).toMeasure {ys _j}) *
        P.toMeasure (Z ⁻¹' {z}) := sorry

/-- Example 8.3.13, degeneration: for `k = 1`, `ℓ = 2` and `S = {0, 1}`, the shares of the two
officers at the points `0` and `1` are `H 0` and `H 0 + σ (Z)`, the construction of Example 8.26
with the additive group `ZMod p`. -/
theorem degenerate_two_share (C : Encoding U p) (H : Fin 1 → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∈ S) (h1 : (1 : ZMod p) ∈ S) (ω : Ω) :
    (fun i : Fin 2 ↦
        thresholdShare C H Z S (fun i : Fin 2 ↦ if i = 0 then ⟨0, h0⟩ else ⟨1, h1⟩) ω i)
      = fun i : Fin 2 ↦ if i = 0 then H 0 ω else H 0 ω + C (Z ω) := sorry

/-- Any coalition of at most `k` distinct points sees an independent uniform tuple, and its
joint law with the original secret factors as a product. -/
theorem smallerCoalition_uniform_independent {m : ℕ} (hm : m ≤ k)
    (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (τ : Fin m → ShareView C S)
    (hτ_inj : Function.Injective fun i ↦ (τ i).val)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (thresholdShare C H Z S τ) (Measure.pi fun _ : Fin m ↦
      (PMF.uniformOfFintype (ZMod p)).toMeasure) P.toMeasure ∧
      IndepFun (thresholdShare C H Z S τ) Z P.toMeasure := by sorry

/-- Decoding the interpolated leading coefficient recovers the original secret. -/
theorem recoverSecret_decoded_eq {ℓ : ℕ} (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (hS : S.card = ℓ) (hp : ℓ ≤ p) (hk : 0 < k) (hℓ : k + 1 ≤ ℓ)
    (T : Fin (k + 1) → ZMod p) (hT : ∀ i, T i ∈ S) (hT_inj : Function.Injective T)
    (decode : ZMod p → U) (hdecode : Function.LeftInverse decode C) (ω : Ω) :
    decode (recoverSecret T (thresholdShare C H Z S (fun i ↦ ⟨T i, hT i⟩) ω)) = Z ω := by
  rw [recoverSecret_eq C H Z S hS hp hk hℓ T hT hT_inj]
  exact hdecode (Z ω)

end Shamir

end ProbabilityTheory
