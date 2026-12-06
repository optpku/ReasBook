/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Basic

/-!
# Notation 3.1.3: functions and families are the same thing

Source Notation 3.1.3. If `f : I → S` is a function we may view `f` as the family
`{xᵢ}ᵢ∈I` with `xᵢ := f i`; conversely a family `{xᵢ}ᵢ∈I` with all entries in some set `S` may be
viewed as the function `f : I → S` given by `f i := xᵢ`. Functions and families are the same thing,
differing only in notation and emphasis.

Lean's canonical owner of an `I`-indexed family over `S` is the function type `I → S`, with
application `f i` and equality principle `funext`. No new owner is introduced.
-/

@[expose] public section

universe u v

/- Notation 3.1.3: a function `f : I → S` and an `I`-indexed family `x i := f i` with entries in `S`
are the same object, differing only in notation and emphasis; equality of the two readings of the same
function is `funext`. -/
#check (funext : {I : Type u} → {S : Type v} → {f g : I → S} → (∀ i, f i = g i) → f = g)

end
