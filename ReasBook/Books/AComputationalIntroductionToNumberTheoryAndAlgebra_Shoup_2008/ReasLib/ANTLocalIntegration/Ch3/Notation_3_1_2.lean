/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_1_1_Composition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_1_2_Powers
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Equiv.Basic

/-!
# Notation 3.1.2: powers of a function

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 17.





The mathematical owner of `fⁿ` is mathlib's iterate `f^[n]` (`Function.iterate`), the homogeneous
case of item 1.1's chain composite `Function.compChainConst` via
`Function.compChainConst_eq_iterate`. The clauses of this label are therefore thin bridges to the
canonical iterate: `f¹ = f` is `Function.iterate_one`, `f⁰ = id` is `Function.iterate_zero`,
bijectivity preservation is `Function.Bijective.iterate`, and the inverse-power law
`(f⁻¹)ⁿ = (fⁿ)⁻¹` is the reusable primitive `Function.iterate_symm` owned by
`Ch3.Notation_3_1_2_Powers`. No new
notation is introduced: the surface is mathlib's `f^[n]`.
-/

@[expose] public section

universe u

namespace Ch3

/-- Notation 3.1.2 (1): the `n`-fold iterate `fⁿ` of an endofunction `f` is mathlib's
`Function.iterate f n`, written `f^[n]`; it is the homogeneous case `Aᵢ = A`, `fᵢ = f` of the chain
composite `fₙ ∘ ⋯ ∘ f₁` of Notation 3.1.1, matching `Function.compChainConst_eq_iterate`. The
boundary cases are recorded by clauses (2)–(3) below. -/
theorem pow_eq_iterate {α : Type u} (f : α → α) (n : ℕ) :
    Function.compChainConst n α (fun _ ↦ f) = f^[n] :=
  Function.compChainConst_eq_iterate n α (fun _ ↦ f) f (fun _ ↦ rfl)

/-- Notation 3.1.2 (2): the source's convention `f¹ = f`, the one-fold power of `f` is `f` itself;
this is mathlib's `Function.iterate_one`. -/
theorem pow_one {α : Type u} (f : α → α) : f^[1] = f :=
  Function.iterate_one f

/-- Notation 3.1.2 (3): the source's convention that `f⁰` is the identity map on `A`; this is
mathlib's `Function.iterate_zero`. -/
theorem pow_zero {α : Type u} (f : α → α) : f^[0] = id :=
  Function.iterate_zero f

/-- Notation 3.1.2 (4): if `f` is a bijection then so is `fⁿ` for every non-negative integer `n`;
this is mathlib's `Function.Bijective.iterate`. -/
theorem pow_bijective {α : Type u} (f : α → α) (n : ℕ) (hf : Function.Bijective f) :
    Function.Bijective (f^[n]) :=
  hf.iterate n

/-- Notation 3.1.2 (5): if `f` is a bijection, the inverse function of `fⁿ` is `(f⁻¹)ⁿ`, written
`f⁻ⁿ`. For a bundled bijection `e : α ≃ α` — the canonical owner of a self-bijection — this is
`(f⁻¹)ⁿ ∘ fⁿ = id`, the reusable primitive `Function.iterate_symm` of
`Ch3.Notation_3_1_2_Powers`. -/
theorem pow_symm {α : Type u} (e : α ≃ α) (n : ℕ) :
    Function.LeftInverse (e.symm : α → α)^[n] (e : α → α)^[n] :=
  Function.iterate_symm e n

-- Canonical Lean anchors for the item: mathlib's iterate `f^[n]` and its power laws, the
-- bijectivity preservation and inverse-iterate laws, and the bundled permutation power `f⁻ⁿ`.
#check Function.iterate_one
#check Function.iterate_zero
#check Function.iterate_add
#check Function.Bijective.iterate
#check Function.LeftInverse.iterate
#check Function.iterate_symm
#check Function.iterate_symm_right
#check Equiv.Perm.coe_pow

end Ch3

end
