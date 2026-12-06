/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Definition 8.3.9: randomized Shamir shares over `ZMod p`

The reusable owners behind Definition 8.3.9 of the book. The secret is a random variable
`Z : Ω → U` on a finite value set `U`, `p` is a prime, `σ : U → ZMod p` is an injective encoding,
the randomizers
`H : Fin k → Ω → ZMod p` are independent of `Z` and uniform, and the share of evaluation point
`s : ZMod p` is the concrete random variable

`Y s = H 0 + H 1 * s + ⋯ + H (k - 1) * s ^ (k - 1) + σ (Z) * s ^ k`.

The owners are:

* `Shamir.Encoding`, the injective encoding `σ`;
* `Shamir.ShareView`, the share type of an officer of a chosen point set `S`;
* `Shamir.shareAt`, the source's `Y s`, together with its polynomial form and its law and
  independence companions.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

namespace Shamir

universe u v w

variable {Ω : Type u} {U : Type w} {k : ℕ} {p : ℕ} [Fact p.Prime]

/-- Freeness of `ZMod p` for a prime `p`, so that the uniform law `PMF.uniformOfFintype` is
available on it. -/
instance instNonemptyZMod (p : ℕ) [Fact p.Prime] : Nonempty (ZMod p) :=
  ⟨0⟩

/-- The source's simple, invertible encoding `σ : U → ZMod p` of secret values. The source's
Example 8.28 uses an unnormalized encoding, so no condition at `0` is imposed here. -/
structure Encoding (U : Type w) (p : ℕ) [Fact p.Prime] where
  /-- The encoding function `σ`. -/
  toFun : U → ZMod p
  /-- The encoding is injective, i.e. the source's "invertible". -/
  injective : Function.Injective toFun

/-- Coercion of an encoding to its underlying function. -/
instance : CoeFun (Encoding U p) (fun _ => U → ZMod p) where
  coe C := C.toFun

/-- Application of an encoding: `C x` is `σ x`. -/
abbrev Encoding.apply (C : Encoding U p) (x : U) : ZMod p := C.toFun x

/-- Companion constructor of an encoding from an injective `σ`. -/
def Encoding.ofInjective (C : U → ZMod p) (hC : Function.Injective C) : Encoding U p where
  toFun := C
  injective := hC

/-- Specification of `Encoding.ofInjective`: its underlying function is the given `σ`. -/
theorem Encoding.ofInjective_toFun (C : U → ZMod p) (hC : Function.Injective C) :
    (Encoding.ofInjective C hC).toFun = C := sorry

/-- The share type of an officer of the point set `S`: the evaluation points `s ∈ S`. -/
structure ShareView (C : Encoding U p) (S : Finset (ZMod p)) where
  /-- The evaluation point `s : S`. -/
  val : ZMod p
  /-- The point belongs to `S`. -/
  mem : val ∈ S

/-- Membership projection of `ShareView`: the officer's point lies in `S`. -/
theorem ShareView.mem' (C : Encoding U p) {S : Finset (ZMod p)} (s : ShareView C S) :
    s.val ∈ S := s.mem

/-- Companion view type of the source's "public value `s` together with the share `Y s`". -/
abbrev ShareWithPublicValue (C : Encoding U p) (S : Finset (ZMod p)) :=
  ShareView C S × ZMod p

/-- The source's share `Y s = H 0 + H 1 * s + ⋯ + H (k - 1) * s ^ (k - 1) + σ (Z) * s ^ k`
at the evaluation point `s ∈ S`, as the concrete random variable `ω ↦ Y_s (ω)`. -/
noncomputable def shareAt (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) : Ω → ZMod p :=
  fun ω ↦ (∑ i : Fin k, H i ω * s.val ^ (i : ℕ)) + C (Z ω) * s.val ^ k

/-- Formula companion of `shareAt`: the source's explicit formula
`Y s = ∑ i < k, H i * s ^ i + σ (Z) * s ^ k` for every sample point `ω`. -/
theorem shareAt_eval (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) (ω : Ω) :
    shareAt C H Z S s ω = (∑ i : Fin k, H i ω * s.val ^ (i : ℕ)) + C (Z ω) * s.val ^ k := sorry

/-- The share `Y s` together with its public value `s`, as given to an officer. -/
noncomputable def shareWithPublicValue (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (s : ShareView C S) : Ω → ShareWithPublicValue C S :=
  fun ω ↦ (s, shareAt C H Z S s ω)

/-- Companion characterization of the officer's packet: the public value is `s` and the share is
`Y s`. -/
theorem shareWithPublicValue_apply (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) (S : Finset (ZMod p)) (s : ShareView C S) (ω : Ω) :
    shareWithPublicValue C H Z S s ω = (s, shareAt C H Z S s ω) := sorry

/-- The share polynomial
`H 0 + H 1 * X + ⋯ + H (k - 1) * X ^ (k - 1) + σ (Z) * X ^ k`, whose evaluation at `s` is
`Y s`. -/
noncomputable def sharePolynomial (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (ω : Ω) : Polynomial (ZMod p) :=
  ∑ i : Fin k, Polynomial.C (H i ω) * Polynomial.X ^ (i : ℕ) +
    Polynomial.C (C (Z ω)) * Polynomial.X ^ k

/-- Evaluation companion of `sharePolynomial`: the share `Y s` is the value of the share
polynomial at `s`. -/
theorem sharePolynomial_eval (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) (ω : Ω) :
    (sharePolynomial C H Z ω).eval s.val = shareAt C H Z S s ω := sorry

/-- The polynomial determined by `k` randomizer coefficients `H i` and the encoded secret
`C (Z ω)` as constant coefficient, evaluated at `s`; this is the scalar value of the source's
`Y s`. -/
noncomputable def shareValue (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U) (ω : Ω)
    (s : ZMod p) : ZMod p :=
  ∑ i : Fin k, H i ω * s ^ ((i : ℕ) + 1) + C (Z ω) * s ^ 0

/-- Application companion of `shareValue`: the emitted share value is the value of the
coefficient-vector polynomial at `s`. -/
theorem shareValue_apply (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U) (ω : Ω)
    (s : ZMod p) :
    shareValue C H Z ω s = ∑ i : Fin k, H i ω * s ^ ((i : ℕ) + 1) + C (Z ω) * s ^ 0 := sorry

/-- Companion of `shareValue`: it recovers the source formula
`∑ i < k, H i * s ^ i + σ (Z) * s ^ k` at `s`. -/
theorem shareValue_apply_secret (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (ω : Ω) (s : ZMod p) :
    shareValue C H Z ω s
      = (∑ i : Fin k, H i ω * s ^ (i : ℕ)) + C (Z ω) * s ^ k := sorry

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]

/-- The single-rationalizer family `Option.elim j Z H` of `Z` together with `H 0, …, H (k-1)`,
packaged so that the mutual-independence hypothesis of `shareAt_hasLaw` has a named owner. -/
noncomputable def secretRandomizerFamily (C : Encoding U p) (H : Fin k → Ω → ZMod p)
    (Z : Ω → U) : Option (Fin k) → Ω → ZMod p := fun j ↦ j.elim (fun ω ↦ C (Z ω)) H

/-- The law companion of Definition 8.3.9: if the randomizers `H i` are uniformly distributed on
`ZMod p`, `Z` is any random variable on the finite value set `U` with the discretely measurable
structure, and the family `H 0, …, H (k-1), Z` is mutually independent, then every officer's share
`Y s` is uniformly distributed on `ZMod p`. -/
theorem shareAt_hasLaw (P : PMF Ω) (C : Encoding U p) (H : Fin k → Ω → ZMod p) (Z : Ω → U)
    (S : Finset (ZMod p)) (s : ShareView C S) (hk : 0 < k)
    (hH : ∀ i : Fin k, HasLaw (H i) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure)
    (hInd : iIndepFun (secretRandomizerFamily C H Z) P.toMeasure) :
    HasLaw (shareAt C H Z S s) (PMF.uniformOfFintype (ZMod p)).toMeasure P.toMeasure := sorry

end Shamir

end ProbabilityTheory
