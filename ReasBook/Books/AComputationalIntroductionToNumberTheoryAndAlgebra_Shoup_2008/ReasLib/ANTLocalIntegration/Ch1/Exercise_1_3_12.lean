/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_7_Factorization

/-!
# Exercise 1.3.12

For a prime `p`, the `p`-adic valuation `ν_p` on `ℤ` (the exponent of `p` in the prime
factorization of a nonzero integer) extends to `ℚ` by
`ν_p (a / b) = ν_p a - ν_p b` for nonzero integers `a, b`. This exercise establishes that:

(a) the extension is well defined, independent of the chosen representative `a / b`;
(b) it is multiplicative: `ν_p (x * y) = ν_p x + ν_p y`;
(c) it satisfies the ultrametric inequality `ν_p (x + y) ≥ min {ν_p x, ν_p y}` and the strict
    inequality `ν_p (x + y) = ν_p x` when `ν_p x < ν_p y`;
(d) it recovers a nonzero rational from its valuations: `x = ±∏_p p ^ (ν_p x)`, the product being
    over all primes with only finitely many nontrivial factors;
(e) it detects integrality: `x ∈ ℤ` if and only if `ν_p x ≥ 0` for every prime `p`.

The data-level owner `ν_p` on `ℚ` is mathlib's `padicValRat p : ℚ → ℤ`, whose defining equation
`padicValRat p q = padicValInt p q.num - padicValNat p q.den` is exactly the book's
`ν_p a - ν_p b` read on the reduced representative `q.num / q.den`. The clauses below are stated
over this owner under the prime hypothesis `[Fact p.Prime]`, split atomically with contiguous
docstring suffixes `(a)`, `(b)`, `(c) (1)`, `(c) (2)`, `(d) (1)`, `(d) (2)`, `(e)`. The finite product
of (d) is expressed through the existing exponent owner `Rat.factorization : ℚ →₀ ℤ`.
-/

public section

namespace Rat

/-- Exercise 1.3.12 (a): the extension `ν_p (a / b) = ν_p a - ν_p b` is unambiguous: it does
not depend on the particular representative `a / b` of a nonzero rational `q`. Two presentations
`q = a₁ /. b₁` and `q = a₂ /. b₂` yield the same integer `padicValInt p a - padicValInt p b`. The
nonzero numerators and denominators are forced by `q ≠ 0`. -/
theorem padicValRat_eq_of_mk {p : ℕ} [Fact p.Prime] (q : ℚ) (a₁ b₁ a₂ b₂ : ℤ) (hq : q ≠ 0)
    (h₁ : q = a₁ /. b₁) (h₂ : q = a₂ /. b₂) :
    (padicValInt p a₁ : ℤ) - padicValInt p b₁ = (padicValInt p a₂ : ℤ) - padicValInt p b₂ :=
  sorry

/-- Defining-formula bridge companion to `padicValRat_eq_of_mk`: for a nonzero rational
`q = a /. b`, the valuation `padicValRat p q` equals `padicValInt p a - padicValInt p b`, the
book's formula read off from mathlib's `padicValRat.defn` via `padicValInt.of_ne_one_ne_zero`. -/
theorem padicValRat_eq_defn {p : ℕ} [Fact p.Prime] {q : ℚ} {a b : ℤ} (hq : q ≠ 0)
    (h : q = a /. b) :
    padicValRat p q = (padicValInt p a : ℤ) - (padicValInt p b : ℤ) :=
  sorry

/-- Exercise 1.3.12 (b): for a prime `p` and nonzero rationals `x, y`, the `p`-adic valuation is
multiplicative: `ν_p (x * y) = ν_p x + ν_p y`. -/
theorem padicValRat_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValRat p (x * y) = padicValRat p x + padicValRat p y :=
  sorry

/-- Exercise 1.3.12 (c) (1): the ultrametric inequality for the `p`-adic valuation on `ℚ`: for a
prime `p` and rationals `x, y` with `x + y ≠ 0`,
`min (ν_p x) (ν_p y) ≤ ν_p (x + y)`. -/
theorem padicValRat_min_add_le {p : ℕ} [Fact p.Prime] {x y : ℚ} (hxy : x + y ≠ 0) :
    min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
  sorry

/-- Exercise 1.3.12 (c) (2): the strict-inequality equality for the `p`-adic valuation on `ℚ`:
for a prime `p` and nonzero rationals `x, y` with `x + y ≠ 0` and `ν_p x < ν_p y`, the sum takes
the smaller valuation, `ν_p (x + y) = ν_p x`. -/
theorem padicValRat_add_eq_left_of_lt {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hxy : x + y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hlt : padicValRat p x < padicValRat p y) :
    padicValRat p (x + y) = padicValRat p x :=
  sorry

/-- Exercise 1.3.12 (d) (1): a nonzero rational is recovered as `x = ±∏_p p ^ (ν_p x)`, the
product being the finitely supported product of the exponent data `Rat.factorization x`, whose
support is exactly the finite set of primes `p` with `ν_p x ≠ 0`. The exponent is a genuine
integer (`zpow`) exponent, so primes occurring in the reduced denominator contribute reciprocal
powers and all primes outside the support contribute `p ^ 0 = 1`; the sign is necessarily
`x.num.sign` since `x` is nonzero. The sign-explicit form is
`padicValRat_prod_factorization_sign`. -/
theorem padicValRat_prod_factorization (x : ℚ) (hx : 0 < x) :
    x = (Rat.factorization x).prod (fun p e ↦ (p : ℚ) ^ (e : ℤ)) :=
  sorry

/-- Sign-explicit form of `padicValRat_prod_factorization`: for nonzero `x` the finite
factorization product is positive and the sign of `x` is the sign of its reduced numerator,
`x = x.num.sign * (Rat.factorization x).prod (fun p e ↦ p ^ (e : ℤ))`. -/
theorem padicValRat_prod_factorization_sign (x : ℚ) (hx : x ≠ 0) :
    x = (x.num.sign : ℚ) * (Rat.factorization x).prod (fun p e ↦ (p : ℚ) ^ (e : ℤ)) :=
  sorry

/-- Exercise 1.3.12 (d) (2): all but finitely many of the factors `p ^ (ν_p x)` are trivial. For a
prime `p`, the prime `p` contributes a nontrivial exponent exactly when
`p ∈ (Rat.factorization x).support`, equivalently when `ν_p x ≠ 0`; the primality hypothesis is
essential because composite bases are not indexed by the exponent family. -/
theorem padicValRat_support_factorization (x : ℚ) {p : ℕ} (hp : p.Prime) :
    p ∈ (Rat.factorization x).support ↔ padicValRat p x ≠ 0 :=
  sorry

/-- Companion to `padicValRat_support_factorization` matching the book's wording that all but
finitely many terms of the product equal `1`: outside the finite support of
`Rat.factorization x`, every factor `p ^ (Rat.factorization x p)` is trivial (with `p = 0`
included). -/
theorem padicValRat_prod_eq_one_of_notMem_support (x : ℚ) {p : ℕ}
    (hp : p ∉ (Rat.factorization x).support) :
    (p : ℚ) ^ ((Rat.factorization x p : ℤ)) = 1 :=
  sorry

/-- Exercise 1.3.12 (e): a rational `x` is an integer exactly when every one of its `p`-adic
valuations is nonnegative, where integrality is surfaced via `Rat.isInt`. This form needs no
nonzero hypothesis: the finite-valued API returns zero at zero, which satisfies the nonnegativity criterion.
The extended valuation below implements the book's value at zero. -/
theorem padicValRat_isInt_iff (x : ℚ) :
    x.isInt ↔ ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x :=
  sorry

/-- Rational valuations have integer values away from zero and infinity at zero. -/
noncomputable def extendedPadicVal (p : ℕ) (x : ℚ) : WithTop ℤ :=
  if x = 0 then ⊤ else (padicValRat p x : WithTop ℤ)

theorem extendedPadicVal_zero (p : ℕ) : extendedPadicVal p 0 = ⊤ := by
  simp [extendedPadicVal]

theorem extendedPadicVal_mul (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    extendedPadicVal p (x*y) = extendedPadicVal p x + extendedPadicVal p y := by sorry

theorem extendedPadicVal_add (p : ℕ) [Fact p.Prime] (x y : ℚ) :
    min (extendedPadicVal p x) (extendedPadicVal p y) ≤ extendedPadicVal p (x+y) ∧
      (extendedPadicVal p x < extendedPadicVal p y →
        extendedPadicVal p (x+y) = extendedPadicVal p x) := by sorry

theorem extendedPadicVal_isInt_iff (x : ℚ) :
    x.isInt ↔ ∀ p : ℕ, p.Prime → 0 ≤ extendedPadicVal p x := by sorry

end Rat

end

-- Canonical mathlib facts behind the statement: the defining equation and representative
-- independence of `ν_p` on `ℚ`, its multiplicativity and the ultrametric/strict transport
-- companions, the `ℤ → ℚ` bridge, the integrality criterion on `ℚ`, and the bundled `Valuation`
-- owner.
#check @padicValRat.defn
#check @padicValRat.mul
#check @padicValRat.min_le_padicValRat_add
#check @padicValRat.add_eq_of_lt
#check @padicValRat.of_int
#check @Rat.den_eq_one_iff
#check @Rat.padicValuation
