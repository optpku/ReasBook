/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Theorem 7.6.2: composition of ring homomorphisms

Source label: **Theorem 7.6.2** (printed in the source as Theorem 7.22).

If `ρ : R →+* R'` and `ρ' : R' →+* R''` are ring homomorphisms, then so is their composition
`ρ' ∘ ρ : R → R''`. The canonical mathlib owner of the composite is the bundled operation
`RingHom.comp : (R' →+* R'') → (R →+* R') → R →+* R''`; the labeled entry below records that
the composite `ρ' ∘ ρ` is the bundled ring homomorphism `RingHom.comp ρ' ρ`.
-/

public section

universe u v w

section

variable {R : Type u} {R' : Type v} {R'' : Type w}
variable [Semiring R] [Semiring R'] [Semiring R'']

/- **Theorem 7.6.2**. If `ρ : R →+* R'` and `ρ' : R' →+* R''` are ring homomorphisms, then
their composition `ρ' ∘ ρ` is again a ring homomorphism, namely the bundled composite
`RingHom.comp ρ' ρ : R →+* R''`. -/
#check (RingHom.comp : (R' →+* R'') → (R →+* R') → (R →+* R''))

end

end
