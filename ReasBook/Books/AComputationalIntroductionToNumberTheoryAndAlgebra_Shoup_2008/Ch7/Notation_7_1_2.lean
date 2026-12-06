/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.NatInt

/-!
# Notation 7.1.2: `0`, `1`, `n_R`, and integer casts in a ring `R`

Shoup, §7.1: for a unital ring `R` one writes `0` for the additive identity `0_R` and `1` for
the multiplicative identity `1_R` when no confusion can arise; one writes `2_R` for `2 · 1_R`,
`3_R` for `3 · 1_R`, and so on; and, when the context is clear, one reads `m ∈ ℤ` as the ring
element `m · 1_R` (an implicit "type cast").

None of these spellings is a new mathematical object. The identities `0_R`/`1_R` are the
canonical `Zero`/`One` instances, the numerals `n_R` are the `NatCast`/`OfNat` instances whose
value is `n • 1`, and the integer "cast" `m ↦ m · 1_R` is mathlib's `Int.cast` (the scalar
multiple `zsmul` of the identity). Following the decision ladder, this notation item owns no
new definition: the labeled main entry below is a typed `#check` block naming the canonical
owners.
-/

public section

universe u

variable {R : Type u} [NonAssocRing R]

/- Notation 7.1.2. When there is no possibility for confusion one may write `0` instead of `0_R`
and `1` instead of `1_R`; for `n = 2, 3, ...` one writes `n_R` for `n · 1_R`; and where the
context is clear an integer `m` really means `m · 1_R`, i.e. the type cast `(m : R)`. In Lean
these are the canonical numeral and cast values, whose value is that scalar multiple of `1`, as
recorded by `Nat.smul_one_eq_cast` and `Int.smul_one_eq_cast`. -/
#check (Nat.smul_one_eq_cast : ∀ {R : Type u} [NonAssocSemiring R] (n : ℕ),
  n • (1 : R) = (n : R))
#check (Int.smul_one_eq_cast : ∀ {R : Type u} [NonAssocRing R] (m : ℤ),
  m • (1 : R) = (m : R))
#check ((2 : R) : R)

end
