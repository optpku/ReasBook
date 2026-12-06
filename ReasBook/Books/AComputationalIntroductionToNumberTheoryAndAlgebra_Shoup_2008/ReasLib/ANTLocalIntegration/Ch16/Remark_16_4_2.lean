/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Remark 16.4.2

"A computational introduction to number theory and algebra", §16.4 (*Polynomial evaluation*):

> Just as for rings, we say that `α` is a root of `g` if `g(α) = 0_E`.

For fixed `α ∈ E`, the polynomial evaluation map `ρ : R[X] → E`, `g ↦ g(α)`, is the bundled
`R`-algebra homomorphism `Polynomial.aeval α`. The cross-ring root predicate has no canonical
mathlib owner (`Polynomial.IsRoot` is same-ring only), so it is introduced here as `Ch16.IsRootOf`
with bridges to `Polynomial.aeval` and `Polynomial.IsRoot`.
-/

public section

open Polynomial

universe u v

namespace Ch16

/-- Remark 16.4.2: `α` is a root of `g` if `g(α) = 0_E`, where `g : R[X]` and `α : E` for an
`R`-algebra `E`; in Lean notation `Polynomial.aeval α g = 0`. -/
noncomputable def IsRootOf {R : Type u} {E : Type v} [CommSemiring R] [Semiring E]
    [Algebra R E] (g : R[X]) (α : E) : Prop :=
  Polynomial.aeval α g = 0

/-- Remark 16.4.2: `α` is a root of `g` exactly when the evaluation map `ρ = Polynomial.aeval α`
vanishes on `g`. -/
theorem remark_16_4_2_isRootOf_iff {R : Type u} {E : Type v} [CommSemiring R] [Semiring E]
    [Algebra R E] (g : R[X]) (α : E) :
    IsRootOf g α ↔ Polynomial.aeval α g = 0 := sorry

/-- Remark 16.4.2: in the same-ring case `E = R`, the cross-ring root predicate agrees with the
canonical same-ring notion `Polynomial.IsRoot`. -/
theorem remark_16_4_2_isRootOf_iff_isRoot {R : Type u} [CommRing R] (g : R[X]) (a : R) :
    IsRootOf g a ↔ g.IsRoot a := sorry

/-- Remark 16.4.2: the value `g(α)` of the evaluation map `ρ` at `g` is the evaluation
`g.eval₂ (algebraMap R E) α`. -/
theorem remark_16_4_2_aeval_apply {R : Type u} {E : Type v} [CommSemiring R] [Semiring E]
    [Algebra R E] (g : R[X]) (α : E) :
    Polynomial.aeval α g = g.eval₂ (algebraMap R E) α := sorry

/-- Remark 16.4.2: the evaluation map `ρ = Polynomial.aeval α` sends `X` to `α`. -/
theorem remark_16_4_2_aeval_X {R : Type u} {E : Type v} (α : E) [CommSemiring R] [Semiring E]
    [Algebra R E] :
    Polynomial.aeval α (Polynomial.X : R[X]) = α := sorry

end Ch16

end
