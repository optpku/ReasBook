/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs

/-!
# The ambient vector space `V` over `F` (Assumption 13.5.2)

Shoup, Section 13.5 "Vector spaces and dimension": *throughout the rest of this section, `V`
denotes a vector space over `F`*. Together with Assumption 13.5.1 (`F` is a field) this fixes the
ambient carrier used by the rest of the section. It is a section-scoped hypothesis, not a new
mathematical object, so no declaration is introduced.

Mathlib's `Module` is a general class over a `Semiring` and an `AddCommMonoid`; it is not by
itself the notion of a vector space. An `F`-vector space is the combination of the three class
assumptions `[Field F] [AddCommGroup V] [Module F V]`. Downstream items should bind these class
assumptions directly rather than define a wrapper, and should not import this file for API.
-/

universe u v

/-
Assumption 13.5.2: throughout the rest of this section, `V` denotes a vector space over
the field `F`; the canonical hypothesis set is the bundle `[Field F] [AddCommGroup V]
[Module F V]`, checked as a whole here.
-/
#check ∀ (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V], Module F V
