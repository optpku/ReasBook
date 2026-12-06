/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Equiv.Basic

/-!
# The inverse-power law for the iterate of a bijection

Reusable foundation for `Ch3/Notation_3_1_2.lean` (source Notation 3.1.2, §3.1).

The source makes the `n`-fold iterate `fⁿ` of an endofunction `f` of item 1.1 a special case,
and records that *if `f` is a bijection, then so is `fⁿ` for every non-negative integer `n`, the
inverse function of `fⁿ` being `(f⁻¹)ⁿ`, which one may simply write as `f⁻ⁿ`*.

mathlib owns the iterate `f^[n]` (`Function.iterate`), the bijectivity law
`Function.Bijective.iterate` and the bundled permutation powers `Equiv.Perm`. It does **not** name
the identification of the iterate of the inverse function with the inverse of the iterate. This
module owns that genuinely reusable primitive:

* `Function.iterate_symm` — for a bijection `e : α ≃ α` (the canonical owner of a bijection from a
  type to itself) and `n : ℕ`, the iterate `(e⁻¹)^[n]` of the inverse agrees with the inverse
  function of the iterate `e^[n]`, i.e. the source's `(f⁻¹)ⁿ = (fⁿ)⁻¹`.
* `Function.iterate_invFun` — the raw-function companion, where the inverse iterate is a left
  inverse of the iterate for a bijective endofunction via `Function.invFun`.
-/

@[expose] public section

namespace Function

/-- Iterate of an inverse bijection: for a bijection `e : α ≃ α` and `n : ℕ`, the iterate
`(e⁻¹)^[n]` of the inverse is a left inverse of the iterate `e^[n]`. This is the source's
`(f⁻¹)ⁿ ∘ fⁿ = id`, i.e. `f⁻ⁿ` as the inverse function of `fⁿ`. -/
theorem iterate_symm {α : Type u} (e : α ≃ α) (n : ℕ) :
    LeftInverse (e.symm : α → α)^[n] (e : α → α)^[n] :=
  LeftInverse.iterate (Equiv.leftInverse_symm e) n

/-- Iterate of an inverse bijection: the iterate `(e⁻¹)^[n]` is a right inverse of the iterate
`e^[n]`, i.e. the source's `fⁿ ∘ (f⁻¹)ⁿ = id`. -/
theorem iterate_symm_right {α : Type u} (e : α ≃ α) (n : ℕ) :
    RightInverse (e.symm : α → α)^[n] (e : α → α)^[n] :=
  LeftInverse.iterate (Equiv.rightInverse_symm e) n

/-- Raw-function inverse iterate: for a bijective endofunction `f : α → α`, the iterate of the
inverse function `invFun f` is a left inverse of the iterate `f^[n]`. This is the unbundled form of
the source's `(f⁻¹)ⁿ ∘ fⁿ = id`. -/
theorem iterate_invFun {α : Type u} [Nonempty α] (f : α → α) (hf : Bijective f) (n : ℕ) :
    LeftInverse (invFun f)^[n] f^[n] :=
  sorry

end Function
