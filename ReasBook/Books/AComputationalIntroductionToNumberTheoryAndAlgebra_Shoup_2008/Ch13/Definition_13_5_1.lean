/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs

/-!
# Definition 13.5.1: vector spaces

Shoup, **Definition 13.5.1**: a module over a field is also called a vector space;
in particular an `F`-module is an `F`-vector space, or a vector space over `F`.

Mathlib has no separate vector-space typeclass: an `R`-module with `[Field R]` and
`[AddCommGroup M]` is an `R`-vector space, and `Module` is the canonical owner. No new
declaration is introduced.
-/

universe u v

section

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/- Definition 13.5.1: a module over a field is called a vector space. Concretely, an `F`-module is
an `F`-vector space, or a vector space over `F`: the setup is a field `F`, a commutative additive
group `V`, and a `Module F V` instance. Mathlib has no separate vector-space typeclass, so
`Module` is the canonical owner. -/
#check (Module F V : Type (max u v))

end
