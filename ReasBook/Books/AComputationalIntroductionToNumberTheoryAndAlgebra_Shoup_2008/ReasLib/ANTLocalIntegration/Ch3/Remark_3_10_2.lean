/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Remark 3.10.2: the classical `O(ℓ ^ 2)` cost model as the default

This remark closes the notes of §3.6 by fixing, for the remainder of the source text, the *default*
cost model for integer arithmetic: "unless otherwise specified, we shall always use the classical
`O(ℓ ^ 2)` bounds for integer multiplication and division". The remark gives three reasons for this
choice and one caveat:

1. the classical bounds are simple and are reasonably reliable predictors of actual performance for
   small to moderately sized inputs;
2. for relatively large numbers the classical algorithms are not the best — Karatsuba's
   multiplication algorithm and the related division algorithms overtake them on inputs of a
   thousand bits or so, where "the exact crossover depends on myriad implementation
   details";
3. the even faster algorithms of §3.5 are typically only interesting for truly huge inputs, of
   bit length around `10 ^ 5`–`10 ^ 6`.

Only the first clause states a mathematical convention: the running-time function `M : ℕ → ℝ` used
throughout the rest of the text is bounded above by a constant multiple of `ℓ ^ 2`. This is the
reusable, proof-irrelevant, noncanonical hypothesis predicate `Ch3.IsClassicalBound` below, defined
as the canonical asymptotic estimate `M =O[atTop] (fun ℓ ↦ (ℓ : ℝ) ^ 2)`. Since the source fixes
lengths as bit lengths (see `Ch3.Definition_3_9_1_WellBehaved`), the lengths are natural numbers.
Constant factors are allowed in this reading, so `fun ℓ ↦ 2 * ℓ ^ 2` and `fun ℓ ↦ ℓ ^ 2 + ℓ` are
both classical bounds.

Clauses 2 and 3 are qualitative, empirical narration — the source itself warns that the crossover
"depends on myriad implementation details" and states them as experience rather than a
proposition. They assert no mathematical fact that the chapter axiomatizes, so they are recorded
here as prose; only the `O(ℓ ^ 2)` convention is formalized. The `#check`s at the end record the
canonical big-O vocabulary the remark invokes.
-/

public section

namespace Ch3

open Filter Asymptotics

/-- Remark 3.10.2 (the classical `O(ℓ ^ 2)` default): a cost function `M : ℕ → ℝ` is a *classical
bound* when it is asymptotically bounded above by `fun ℓ ↦ (ℓ : ℝ) ^ 2`, i.e.
`M =O[atTop] (fun ℓ ↦ (ℓ : ℝ) ^ 2)`. This is the source's convention that "unless otherwise
specified, we shall always use the classical `O(ℓ ^ 2)` bounds for integer multiplication and
division". The estimate is a `Prop`-valued, proof-irrelevant condition on the explicit cost function
`M`; the choice of cost model is a noncanonical convention of the text, so it is meant to be used
as a hypothesis rather than registered as a global instance. -/
def IsClassicalBound (M : ℕ → ℝ) : Prop := M =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2)

/-- The defining unfolding of `IsClassicalBound`: `M` is a classical bound exactly when `M` differs
from `fun ℓ ↦ (ℓ : ℝ) ^ 2` by a constant factor asymptotically. This is the normal form at which
later cost statements can rewrite the predicate without unfolding it by hand. -/
theorem isClassicalBound_iff (M : ℕ → ℝ) :
    IsClassicalBound M ↔ M =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2) :=
  sorry

/-- The default quadratic model itself is a classical bound:
`IsClassicalBound (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 : ℕ → ℝ)`. This records that the convention is satisfiable by
the source's designated `ℓ ^ 2` model. -/
theorem isClassicalBound_sq : IsClassicalBound (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 : ℕ → ℝ) :=
  sorry

/-- The source's constant tolerance: if `M` is a classical bound then so is every positive constant
multiple `fun ℓ ↦ c * M ℓ`, with `c > 0`. This captures the fact that the `O(ℓ ^ 2)` reading allows
constant factors, unlike an exact-equality reading. -/
theorem isClassicalBound_const_mul {M : ℕ → ℝ} (hM : IsClassicalBound M) {c : ℝ} (hc : 0 < c) :
    IsClassicalBound (fun ℓ : ℕ ↦ (c * M ℓ : ℝ)) :=
  sorry

end Ch3

-- Remark 3.10.2: the convention invokes the chapter-wide big-O vocabulary. The canonical owner of
-- the `O(ℓ ^ 2)` estimate is mathlib's `Asymptotics.IsBigO`, with explicit-constant form
-- `Asymptotics.IsBigOWith`; the chapter's standing eventual-definedness and eventual-positivity
-- hypotheses are owned by `Ch3.Definition_3_2_1_Eventually`, and the length `ℓ` is the bit length
-- `Nat.size`.
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Asymptotics.EventuallyDefined
#check Asymptotics.EventuallyPositive
#check Nat.size
#check Ch3.IsClassicalBound

end
