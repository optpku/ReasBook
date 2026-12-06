/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Notation 7.5.4: congruence modulo the principal ideal `dR`

Shoup, §7.3 Ideals and quotient rings, Notation 7.5.4:

> If `I = dR`, then `a ≡ b (mod I)` if and only if `d ∣ (a - b)`, and one may write this
> congruence as `a ≡ b (mod d)`. We may also write `[a]_d` instead of `[a]_I`.

Over `ℤ` the principal ideal `dR` is `Ideal.span {(d : ℤ)}`. Mathlib already owns the
congruence predicates: `a ≡ b [ZMOD d]` is `Int.ModEq d a b`, and `a ≡ b [SMOD I]` is
`SModEq I a b`. The residue class `[a]_d` is the quotient class
`Ideal.Quotient.mk (Ideal.span {(d : ℤ)}) a`. The entries below are thin bridges between
these canonical owners, so no new notation or bundled residue-class type is introduced.
-/

open Ideal

public section

namespace Int

/-- Notation 7.5.4 (1): for the principal ideal `I = dℤ`, the integer congruence
`a ≡ b (mod d)`, i.e. `d ∣ a - b`, is the same relation as the ideal congruence
`a ≡ b [SMOD Ideal.span {d}]`. -/
theorem modEq_iff_smodEq_span (d a b : ℤ) :
    Int.ModEq d a b ↔ SModEq (Ideal.span {(d : ℤ)}) a b :=
  sorry

/-- Notation 7.5.4 (2): the integer congruence `a ≡ b (mod d)` is exactly the equality of
residue classes `[a]_d = [b]_d` in `ℤ ⧸ Ideal.span {(d : ℤ)}`. -/
theorem modEq_iff_smodEq_class (d a b : ℤ) :
    Int.ModEq d a b ↔
      Ideal.Quotient.mk (Ideal.span {(d : ℤ)}) a = Ideal.Quotient.mk (Ideal.span {(d : ℤ)}) b :=
  sorry

/-- Notation 7.5.4 (3): divisibility of the difference, `d ∣ a - b`, is the same as the
integer congruence `a ≡ b (mod d)`, stated with the source's subtraction orientation. -/
theorem dvd_sub_iff_modEq (d a b : ℤ) :
    d ∣ a - b ↔ Int.ModEq d a b :=
  sorry

end Int

universe v
theorem Ch7.mod_principal_iff_dvd_sub {R : Type v} [CommRing R] (d a b : R) :
    Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b ↔
      d ∣ a - b := by
  sorry


end

universe u

-- Canonical mathlib form of the divisibility criterion for the integer
-- congruence `a ≡ b (mod n)`, oriented as `n ∣ b - a`.
#check (Int.modEq_iff_dvd :
  ∀ {n a b : ℤ}, a ≡ b [ZMOD n] ↔ n ∣ b - a)

-- Mathlib's `SModEq` membership description of ideal congruence
-- `a ≡ b (mod I)`.
#check (SModEq.sub_mem :
  ∀ {R : Type u} [Ring R] {U : Ideal R} {x y : R}, x ≡ y [SMOD U] ↔ x - y ∈ U)

-- Membership in a principal ideal is divisibility by its generator,
-- the canonical owner of the source's `dR` condition.
#check (@Ideal.mem_span_singleton :
  ∀ {α : Type u} [CommSemiring α] {x y : α}, x ∈ Ideal.span {y} ↔ y ∣ x)
