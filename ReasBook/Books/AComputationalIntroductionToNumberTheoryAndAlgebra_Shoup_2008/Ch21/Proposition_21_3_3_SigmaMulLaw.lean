/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# The σ-composition law of Proposition 21.3.3

Shoup, Proposition 21.3.3, records that the endomorphism family `σ_k` of the AKS analysis composes
multiplicatively, `σ_a ∘ σ_b = σ_{a b}`, with the product of exponents read modulo `r`. This module
owns the representative-level form of that law as concrete `Prop` data, independent of the exponent
loci `PowAction.C`/`PowAction.D`, so that the σ-power core
`Ch21.Notation_21_3_1_PowAction` can refer to it without an import cycle.
-/

public section

universe u

variable {E : Type u} [CommRing E]

namespace PowAction

/-- The σ-composition hypothesis behind Proposition 21.3.3: on residue representatives the
endomorphism family satisfies `σ a * σ b = σ (a * b : ZMod r).val` for all `a, b < r`, i.e.
`σ_a ∘ σ_b = σ_{a b}` with the product of exponents read modulo `r`. -/
def sigmaMulLaw (σ : ℕ → E →+* E) (r : ℕ) : Prop :=
  ∀ a b : ℕ, a < r → b < r → σ a * σ b = σ ((a * b : ZMod r).val)

/-- Unfolding specification of `sigmaMulLaw`: `sigmaMulLaw σ r` is exactly the residue-level
multiplicativity condition `∀ a b < r, σ a * σ b = σ (a * b : ZMod r).val`. -/
theorem sigmaMulLaw_def (σ : ℕ → E →+* E) (r : ℕ) :
    sigmaMulLaw σ r ↔
      ∀ a b : ℕ, a < r → b < r → σ a * σ b = σ ((a * b : ZMod r).val) := sorry

end PowAction

end
