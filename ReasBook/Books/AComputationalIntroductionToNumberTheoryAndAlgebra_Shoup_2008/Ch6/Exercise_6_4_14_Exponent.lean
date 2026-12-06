/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Finset.Preimage

/-!
# The prime-exponent map `ℚ* → Map#(ℤ⁺, ℤ)`

Reusable foundation for Shoup, Exercise 6.35 (carried under this item's label `Exercise 6.4.14`,
§6.4). The source's `ℤ⁺` is the type `ℕ+` of positive integers and `Map#(ℤ⁺, ℤ)` is the group of
finitely supported maps `ℤ⁺ → ℤ`. The prime-exponent map sends a nonzero rational `q` to the
integer-valued finitely supported function on `ℤ⁺` whose value at `n` is
`v_n(|q|.num) - v_n(|q|.den)`, i.e. the exponent of `n` in the factorization of the positive
rational `|q|`; it is `0` away from the primes dividing `q`.

The reusable owner is `Ch6.ratAbsExponent : ℚˣ →+ (ℕ+ →₀ ℤ)`. Its value law and the bridge
identifying the square subgroup `(ℚ*)²` with "all exponents even" are exposed by the companion
lemmas below.
-/

public section

universe u

namespace Ch6

/-- The underlying exponent function of `Ch6.ratAbsExponent`: for a nonzero rational `q` and a
positive integer `n`, the integer `v_n(num) - v_n(den)`, i.e. the exponent of `n` in the
factorization of `|q|`. -/
noncomputable def ratAbsExponentFun (q : ℚˣ) (n : ℕ+) : ℤ :=
  (((q : ℚ).num.natAbs).factorization (n : ℕ) : ℤ) - (((q : ℚ).den).factorization (n : ℕ) : ℤ)

/-- The finite set of positive integers dividing `|q|.num` or `|q|.den`, which supports the
exponent function of `q`. -/
noncomputable def ratAbsExponentIndexFinset (q : ℚˣ) : Finset ℕ :=
  ((q : ℚ).num.natAbs).factorization.support ∪ ((q : ℚ).den).factorization.support

/-- The explicit finite support of the exponent function of `q`: the positive integers that occur
in the factorization of `|q|.num` or of `|q|.den`. This is the finite set used to build
`Ch6.ratAbsExponent` with a computable support, so that its non-Prop data does not depend on
`Classical.choice` applied to a finiteness proof. -/
noncomputable def ratAbsExponentSupport (q : ℚˣ) : Finset ℕ+ :=
  Finset.preimage (ratAbsExponentIndexFinset q) PNat.val
    (fun _ _ _ _ h => PNat.coe_injective h)

/-- The finitely supported exponent function of a nonzero rational `q`, built on the explicit
finite support `Ch6.ratAbsExponentSupport q`, so its data does not depend on a choice of finiteness
witness. -/
noncomputable def ratAbsExponentFinsupp (q : ℚˣ) : ℕ+ →₀ ℤ :=
  Finsupp.onFinset (ratAbsExponentSupport q) (ratAbsExponentFun q) (by
    intro n hn
    by_contra h
    have h' : (n : ℕ) ∉ ratAbsExponentIndexFinset q := by
      intro hc
      exact h (by
        simp only [ratAbsExponentSupport]
        rw [Finset.mem_preimage]
        exact hc)
    rw [ratAbsExponentIndexFinset, Finset.mem_union, not_or] at h'
    simp only [Finsupp.mem_support_iff, not_not] at h'
    obtain ⟨h1, h2⟩ := h'
    simp only [ratAbsExponentFun, h1, h2, Int.ofNat_zero, sub_zero] at hn
    exact hn rfl)

/-- The prime-exponent map of Exercise 6.4.14: the multiplicative homomorphism
`ℚ* → Map#(ℤ⁺, ℤ)` sending a nonzero rational `q` to the integer-valued finitely supported
function `n ↦ v_n(|q|.num) - v_n(|q|.den)` on the positive integers `ℤ⁺ = ℕ+`, read as the
multiplicative group `Multiplicative (ℕ+ →₀ ℤ)` attached to the additive group `Map#(ℤ⁺, ℤ)`. -/
noncomputable def ratAbsExponent : ℚˣ →* Multiplicative (ℕ+ →₀ ℤ) where
  toFun q := Multiplicative.ofAdd (ratAbsExponentFinsupp q)
  map_one' := sorry
  map_mul' := sorry

/-- Value law for the prime-exponent map of Exercise 6.4.14: at a positive integer `n`, the exponent
map returns `v_n(num) - v_n(den)` of the underlying rational. -/
theorem ratAbsExponent_apply (q : ℚˣ) (n : ℕ+) :
    Multiplicative.toAdd (ratAbsExponent q) n = ratAbsExponentFun q n :=
  sorry

/-- `Map#(ℤ⁺, ℤ)` is nontrivial only at primes: the exponent map of `q` vanishes at every positive
integer `n` that is not prime. -/
theorem ratAbsExponent_eq_zero_of_not_prime (q : ℚˣ) {n : ℕ+} (hn : ¬ (n : ℕ).Prime) :
    Multiplicative.toAdd (ratAbsExponent q) n = 0 :=
  sorry

/-- Bridge between the square subgroup `(ℚ*)² = Subgroup.square ℚˣ` and the exponent map: a nonzero
rational `q` is a square in `ℚ*` exactly when its sign is positive and every exponent
`v_n(|q|)` is even. This is the criterion used to identify the kernel of the parity character in
part (b) of Exercise 6.4.14. -/
theorem mem_square_iff_even_exponent (q : ℚˣ) :
    q ∈ Subgroup.square ℚˣ ↔
      0 < (q : ℚ) ∧ ∀ n : ℕ+, Even (Multiplicative.toAdd (ratAbsExponent q) n) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by the exponent-map foundation: the finitely supported function
-- type `ℕ+ →₀ ℤ`, the square subgroup `Subgroup.square`, `Nat.factorization`, and the
-- numerator/denominator normal form of a rational.
#check @Nat.factorization
#check @Nat.factorization_mul
#check @Rat.num
#check @Rat.den
#check @Subgroup.square
#check @Subgroup.mem_square
#check @IsSquare
#check Ch6.ratAbsExponent
#check @Ch6.ratAbsExponent_apply
#check @Ch6.ratAbsExponent_eq_zero_of_not_prime
#check @Ch6.mem_square_iff_even_exponent
