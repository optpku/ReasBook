/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Even

/-!
# Theorem 2.9.8: `γ ^ 2 = β ^ 2` in `Z*_{p^e}` forces `γ = ± β`

Source (Shoup, printed as Theorem 2.25, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an
odd prime, let `e` be a positive integer, and let `γ, β ∈ Z*_{p^e}`. Then `γ ^ 2 = β ^ 2` if and
only if `γ = ± β`.

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; the source's `γ = ± β` is the disjunction `γ = β ∨ γ = -β`.
Primality is carried as the canonical instance `[Fact p.Prime]`; the oddness `Odd p` and the
positivity `0 < e` are explicit source hypotheses rather than typeclass data.

The binary criterion over a unit group of a domain is owned by mathlib as
`Units.sq_eq_sq_iff_eq_or_eq_neg` (with ring-level parent `sq_eq_sq_iff_eq_or_eq_neg`), but
`ZMod (p ^ e)` is not a domain for `e ≥ 2`, so the ring-level owner does not apply and the source
case is stated here directly over the unit group `(ZMod (p ^ e))ˣ`. The oddness of `p` is the
genuine side condition separating `β` from `-β`, the same condition used by the square-roots-of-`1`
owner `ZMod.sq_eq_one_iff_prime_pow_units` of Theorem 2.9.7.
-/

public section

namespace ZMod

/-- Theorem 2.9.8: let `p` be an odd prime and `e` a positive integer. For units
`γ, β ∈ Z*_{p^e} = (ZMod (p ^ e))ˣ`, the equality `γ ^ 2 = β ^ 2` holds if and only if
`γ = β ∨ γ = -β`, the source's `γ = ± β`. This is the source-faithful specialization of the
Mathlib owner `Units.sq_eq_sq_iff_eq_or_eq_neg` to the unit group of the prime-power residue
ring. -/
theorem sq_eq_sq_iff_prime_pow_units (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    (γ β : (ZMod (p ^ e))ˣ) :
    γ ^ 2 = β ^ 2 ↔ γ = β ∨ γ = -β :=
  sorry

/-- Extract-style companion for Theorem 2.9.8: let `p` be an odd prime and `e` a positive integer.
If the units `γ, β ∈ (ZMod (p ^ e))ˣ` satisfy `γ ^ 2 = β ^ 2`, then `γ = β ∨ γ = -β`. This is the
forward direction of the source biconditional, exposed for theorem-hypothesis use. -/
theorem eq_or_eq_neg_of_sq_eq_sq_prime_pow_units (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) {γ β : (ZMod (p ^ e))ˣ} (h : γ ^ 2 = β ^ 2) :
    γ = β ∨ γ = -β :=
  sorry

/-- Dividing equal squares of units gives a quotient whose square is one. -/
theorem inv_mul_sq_eq_one_of_sq_eq_sq_prime_pow_units (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) {γ β : (ZMod (p ^ e))ˣ} (h : γ ^ 2 = β ^ 2) :
    (β⁻¹ * γ)^2 = 1 :=
  sorry

end ZMod

end

-- Canonical anchors for this item (the general unit-group owner and the oddness facts separating
-- `β` from `-β`): pure reuse, not new declarations.
#check @Units.sq_eq_sq_iff_eq_or_eq_neg
#check @sq_eq_sq_iff_eq_or_eq_neg
#check @ZMod.ne_neg_self
