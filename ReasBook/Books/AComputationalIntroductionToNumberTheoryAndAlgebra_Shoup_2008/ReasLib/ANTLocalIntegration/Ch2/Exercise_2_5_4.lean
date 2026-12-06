/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_5_4_ReducedCancel
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod

/-!
# Exercise 2.5.4 (printed as Exercise 2.22): cancelling a squared factor modulo a square-free `n`

Source: suppose `n` is square-free (see Exercise 1.15), and let `α, β, γ ∈ Z_n`. Show that
`α ^ 2 β = α ^ 2 γ` implies `α β = α γ`.

Translation dictionary: the residue ring `Z_n` is `ZMod n`; `α ^ 2` is `α ^ 2`; "`n` is square-free"
is the explicit source hypothesis `hn : Squarefree n`. The mathematics is a cancellation of one
factor of `α` from a squared factor, valid precisely because square-freeness makes `ZMod n` reduced
(no nonzero nilpotents). The reduced-ring mechanism is encapsulated in the reusable owner
`IsReduced.mul_eq_mul_of_pow_two_mul_eq` of the item-owned module
`Ch2.Exercise_2_5_4_ReducedCancel`; the labelled entry below specializes it through mathlib's
`isReduced_zmod`.
-/

public section

namespace ZMod

/-- Exercise 2.5.4: if `n` is square-free and `α, β, γ ∈ Z_n` satisfy `α ^ 2 * β = α ^ 2 * γ`, then
`α * β = α * γ`. Square-freeness of `n` makes the residue ring `ZMod n` reduced, so the squared
factor `α ^ 2` may be cancelled down to `α`; this specializes the reusable core
`IsReduced.mul_eq_mul_of_pow_two_mul_eq` via `isReduced_zmod`. -/
theorem mul_eq_mul_of_squarefree_of_pow_two_mul_eq {n : ℕ} (hn : Squarefree n) (α β γ : ZMod n)
    (h : α ^ 2 * β = α ^ 2 * γ) : α * β = α * γ :=
  sorry

end ZMod

-- Canonical mathlib anchors underlying the square-free hypothesis of the main entry and the
-- reducedness of `Z_n` that powers the cancellation.
#check @Squarefree
#check @isReduced_zmod
#check @IsReduced
#check @eq_zero_of_pow_eq_zero

end
