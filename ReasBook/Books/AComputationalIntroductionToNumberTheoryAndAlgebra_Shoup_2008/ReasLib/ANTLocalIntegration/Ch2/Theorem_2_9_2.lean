/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.ZMod.Basic

/-!
# Theorem 2.9.2: equal unit squares have equal bases up to sign

Source (Shoup, printed as Theorem 2.19, §2.8.1 "Quadratic residues modulo `p`"): let `p` be an
odd prime and `γ, β ∈ Z_p^*`. Then `γ ^ 2 = β ^ 2` if and only if `γ = ± β`.

Translation dictionary used below: the unit group `Z_p^*` is the bundled unit group
`(ZMod p)ˣ`, and the source's `γ = ± β` is the disjunction `γ = β ∨ γ = -β`. Primality is
carried as the canonical instance `[Fact p.Prime]`, which supplies `Field (ZMod p)` and hence
`NoZeroDivisors (ZMod p)`.

The general biconditional for units over a commutative ring with no zero divisors is owned by
mathlib as `Units.sq_eq_sq_iff_eq_or_eq_neg`. The labeled entry below is the thin,
source-faithful specialization of that canonical fact to the residue unit group; no new owner of
the mathematics is introduced. The oddness hypothesis is retained for fidelity to the source
setup, although the biconditional itself does not require it.
-/

public section

namespace ZMod.Units

/-- Theorem 2.9.2: for an odd prime `p` and units `γ, β ∈ Z_p^* = (ZMod p)ˣ`, one has
`γ ^ 2 = β ^ 2` if and only if `γ = β ∨ γ = -β`, i.e. `γ = ± β`. This is a direct
specialization of mathlib's `Units.sq_eq_sq_iff_eq_or_eq_neg` to the residue unit group, using the
`NoZeroDivisors (ZMod p)` instance supplied by `[Fact p.Prime]`. -/
theorem sq_eq_sq_iff_eq_or_eq_neg (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (γ β : (ZMod p)ˣ) :
    γ ^ 2 = β ^ 2 ↔ γ = β ∨ γ = -β :=
  by
    letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
    letI : NoZeroDivisors (ZMod p) := ⟨by
      intro a b hab
      have hab' : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff (a.val * b.val) p).mp (by
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hab)
      rcases (Fact.out : Nat.Prime p).dvd_mul.mp hab' with ha | hb
      · left
        simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff a.val p).mpr ha
      · right
        simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff b.val p).mpr hb⟩
    exact _root_.Units.sq_eq_sq_iff_eq_or_eq_neg

end ZMod.Units

end
