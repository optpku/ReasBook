/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Two-share additive secret sharing: shares and reconstruction data

Reusable owners behind Example 8.3.11 of §8.3 (source Example 8.26). A launch code
`Z : Ω → U` is encoded by `σ : U → G` into a finite additive abelian group `G`; the first
officer holds the uniformly random share `W : Ω → G`, the second officer holds
`Y := W + σ ∘ Z`, and both shares together recover `Z = σ⁻¹ (Y - W)`.

This module contains only the concrete data (share formulas and the reconstruction formula);
independence and correctness are stated in `Ch8/Example_8_3_11_Properties.lean`.
-/

open ProbabilityTheory

universe u v w

@[expose] public section

namespace ProbabilityTheory

namespace SecretSharing

variable {G : Type v} [AddCommGroup G]
variable {Ω : Type u}
variable {U : Type w}

/-- The first share of the two-officer scheme: the random pad `W` itself. -/
def share₁ (W : Ω → G) : Ω → G := W

/-- The second share of the two-officer scheme: `Y := W + σ ∘ Z`, the random pad plus the encoded
launch code. -/
def share₂ (σ : U → G) (W : Ω → G) (Z : Ω → U) : Ω → G :=
  fun ω ↦ W ω + σ (Z ω)

/-- `share₂` unfolds to `ω ↦ W ω + σ (Z ω)`. -/
theorem share₂_apply (σ : U → G) (W : Ω → G) (Z : Ω → U) (ω : Ω) :
    share₂ σ W Z ω = W ω + σ (Z ω) := sorry

/-- Reconstruction of the launch code from both shares: given share values `w` and `y`, the code is
`σ⁻¹ (y - w)`, where `σ⁻¹` is the inverse selection `Function.invFun σ` of the encoding `σ`, which
is injective in the source scheme. -/
noncomputable def secretFromShares [Nonempty U] (σ : U → G) (W : Ω → G) (y : Ω → G) : Ω → U :=
  fun ω ↦ Function.invFun σ (y ω - W ω)

/-- `secretFromShares` unfolds to `ω ↦ Function.invFun σ (y ω - W ω)`. -/
theorem secretFromShares_apply [Nonempty U] (σ : U → G) (W : Ω → G) (y : Ω → G) (ω : Ω) :
    secretFromShares σ W y ω = Function.invFun σ (y ω - W ω) := sorry

end SecretSharing

end ProbabilityTheory
