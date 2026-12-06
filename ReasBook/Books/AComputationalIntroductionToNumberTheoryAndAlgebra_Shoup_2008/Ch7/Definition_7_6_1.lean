/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Definition 7.6.1: ring homomorphisms

A function `ρ` from a ring `R` to a ring `R'` is called a **ring homomorphism** if

(i) `ρ` is a group homomorphism with respect to the underlying additive groups of `R` and `R'`,
(ii) `ρ (a * b) = ρ a * ρ b` for all `a, b ∈ R`, and
(iii) `ρ (1_R) = 1_{R'}`.

Expanding (i), the requirements are that for all `a, b ∈ R` we have `ρ (a + b) = ρ a + ρ b` and
`ρ (a * b) = ρ a * ρ b`, and that `ρ (1_R) = 1_{R'}`.

The canonical mathlib owner of this notion is `RingHom`, which bundles exactly these clauses: it
extends the additive-group side through `RingHom.toAddMonoidHom : R →+ R'` (a bundled
`AddMonoidHom`, `.map_add` giving clause (i)), carries the multiplicative clause (ii) through
`RingHom.map_mul`, and the unital clause (iii) through `RingHom.map_one`. Following the decision
ladder this item is therefore a labeled `#check` block naming that canonical owner and its three
clause projections, checked below over the source's own quantifiers (`R`, `R'` two rings; `ρ` a
ring-homomorphism function).

The source's closing remark - that some texts drop clause (iii), and that a ring homomorphism is
in particular an additive group homomorphism (so image and kernel terminology is shared) - is
carried by the additive-group projection `RingHom.toAddMonoidHom`.
-/

public section

universe u v

namespace Ch7

/- Definition 7.6.1: a function `ρ` from a ring `R` to a ring `R'` is a ring homomorphism if
(i) `ρ` is a homomorphism of the underlying additive groups, (ii) `ρ (a * b) = ρ a * ρ b` for all
`a, b ∈ R`, and (iii) `ρ 1 = 1`. Expanding (i), additivity reads `ρ (a + b) = ρ a + ρ b`. The
bundled owner is `RingHom R R'`, notation `R →+* R'`, with additive-group projection
`RingHom.toAddMonoidHom` and clause projections `RingHom.map_add`, `RingHom.map_mul`,
`RingHom.map_one`. -/
#check (RingHom : (R : Type u) → (R' : Type v) → [NonAssocSemiring R] → [NonAssocSemiring R'] →
  Type (max u v))
#check (RingHom.toAddMonoidHom :
  ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R] [NonAssocSemiring R'], (R →+* R') → (R →+ R'))
#check (RingHom.map_add : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R] [NonAssocSemiring R']
  (ρ : R →+* R') (a b : R), ρ (a + b) = ρ a + ρ b)
#check (RingHom.map_mul : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R] [NonAssocSemiring R']
  (ρ : R →+* R') (a b : R), ρ (a * b) = ρ a * ρ b)
#check (RingHom.map_one : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R] [NonAssocSemiring R']
  (ρ : R →+* R'), ρ 1 = 1)

end Ch7
