/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_3_SqRootsOne
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_3_SqRootsOne

/-!
# Theorem 2.9.1: the solutions of `β ^ 2 = 1` modulo a prime `p` are exactly `± 1`

Source (Shoup, printed as Theorem 2.18, §2.8.1 "Quadratic residues modulo `p`"): let `p` be an
odd prime and `β ∈ Z_p`. Then `β ^ 2 = 1` if and only if `β = ± 1`.

Translation dictionary used below: the residue ring `Z_p` is `ZMod p`; the element `β ∈ Z_p` is a
term `β : ZMod p`; `β ^ 2 = 1` is the equality `β ^ 2 = 1`; and the source's `β = ± 1` is the
disjunction `β = 1 ∨ β = -1`. Primality is carried as the canonical instance `[Fact p.Prime]`,
which supplies `Field (ZMod p)` and hence `NoZeroDivisors (ZMod p)`.

Over any commutative ring with no zero divisors the general biconditional
`a ^ 2 = 1 ↔ a = 1 ∨ a = -1` is owned by mathlib as `sq_eq_one_iff`
(gated by `[Ring R] [NoZeroDivisors R]`). The labeled
entries below are thin, source-faithful bridges recovering the source's residue-ring, integer
congruence, and finite-roots-of-`1` readings of that single canonical fact; no new owner of the
mathematics is introduced. The hypothesis that `p` is odd is not needed for the biconditional — it
holds also at `p = 2`, where `1 = -1` — and is only used downstream (Shoup Theorem 2.19) to know
that `1` and `-1` are distinct classes, so it is not carried here.
-/

public section

namespace ZMod

/-- Theorem 2.9.1: for a prime `p` and a residue `β ∈ Z_p`, `β ^ 2 = 1` if and only if
`β = 1 ∨ β = -1`, i.e. `β = ± 1`. This is the main labeled statement, the residue-ring form of
the source criterion, a direct specialization of mathlib's domain-level `sq_eq_one_iff` to
`ZMod p` via the instance `NoZeroDivisors (ZMod p)` supplied by `[Fact p.Prime]`. -/
theorem sq_eq_one_iff_prime (p : ℕ) [Fact p.Prime] (β : ZMod p) :
    β ^ 2 = 1 ↔ β = 1 ∨ β = -1 :=
  by
    have hzero (a : ZMod p) (ha : p ∣ a.val) : a = 0 := by
      apply (val_eq_zero a).mp
      by_contra h
      exact (not_le_of_gt a.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) ha)
    letI : NoZeroDivisors (ZMod p) := ⟨fun {a b} hab => by
      have hdvd : p ∣ a.val * b.val := by
        rw [Nat.dvd_iff_mod_eq_zero, ← val_mul, hab, val_zero]
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with ha | hb
      · exact Or.inl (hzero a ha)
      · exact Or.inr (hzero b hb)⟩
    exact sq_eq_one_iff

/-- Companion to Theorem 2.9.1, integer-congruence reading: for a prime `p` and an integer `b`, the
congruence `b ^ 2 ≡ 1 (mod p)` holds if and only if `b ≡ 1 (mod p) ∨ b ≡ -1 (mod p)`, obtained by
transporting `ZMod.sq_eq_one_iff_prime` along the cast `ℤ → ZMod p`. -/
theorem intCast_sq_eq_one_iff (p : ℕ) [Fact p.Prime] (b : ℤ) :
    (b : ZMod p) ^ 2 = 1 ↔ b ≡ 1 [ZMOD p] ∨ b ≡ -1 [ZMOD p] :=
  by
    rw [sq_eq_one_iff_prime]
    rw [← Int.cast_one, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff]

/-- Companion to Theorem 2.9.1, finite-roots reading: for a prime `p` the square roots of `1`
modulo `p` are exactly the two residue classes `± 1`, i.e. `ZMod.sqRootsOne p = {1, -1}`.
This is the set-level form of the source criterion, matching the project's square-roots-of-`1`
vocabulary `ZMod.sqRootsOne` / `ZMod.mem_sqRootsOne`. -/
theorem sqRootsOne_prime_eq (p : ℕ) [Fact p.Prime] :
    sqRootsOne p = ({1, -1} : Finset (ZMod p)) :=
  by
    ext x
    change x ∈ {x : ZMod p | x ^ 2 = 1}.toFinset ↔ _
    rw [Set.mem_toFinset, Set.mem_setOf_eq, sq_eq_one_iff_prime]
    simp

end ZMod

end
