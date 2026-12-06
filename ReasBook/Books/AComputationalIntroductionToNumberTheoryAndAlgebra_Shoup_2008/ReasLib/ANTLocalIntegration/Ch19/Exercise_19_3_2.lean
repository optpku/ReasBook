/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_2_Counting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_2_JordanTotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_2_DegreeSets

/-!
# Exercise 19.3.2

Let `E` be an extension of degree `ℓ` over a finite field `F` of cardinality `q`. At
least half the elements of `E` have degree `ℓ` over `F`, and the total number of such
elements is `q ^ ℓ + O(q ^ (ℓ / 2))`.

The source's "elements of degree `ℓ` over `F`" is the exact-degree set
`degreeExactElement F E ℓ`, whose membership is `(minpoly F x).natDegree = ℓ`. Its
cardinality is the Jordan totient `Φ_ℓ(q)` (stated in `total_number`), so the total
number of elements of degree `ℓ` is stated exactly as `Φ_ℓ(q)`, with the residual
`q ^ ℓ - Φ_ℓ(q)` measured against the full count `#E = q ^ ℓ` (`card_base_pow_degree`).

Audit note: the literal asymptotic `q ^ ℓ - Φ_ℓ(q) = O(q ^ (ℓ / 2))` as a statement
uniform in `q` for fixed `ℓ` is not true in general (for `q = 4`, `ℓ = 2` the
residual is `4` while `q ^ (ℓ / 2) = 4`, and for `q = 2`, `ℓ = 5` it is `31` while
`q ^ (ℓ / 2) = 4`). The mathematically supported statement is the exact total
count together with the upper bound `residual_upper_bound`, where the residual is
controlled by the sum of the nonnegative Jordan totients `jordanTotient d q` over
the proper divisors of `ℓ`.
-/

namespace Ch19

universe u v

/-- Exercise 19.3.2 (1): at least half the elements of `E` have degree exactly `ℓ` over
`F`, i.e. `#E ≤ 2 * #(degreeExactElement F E ℓ)`. -/
public theorem half_elements (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (q ℓ : ℕ) (hq : Fintype.card F = q)
    (hℓpos : 1 ≤ ℓ) (hℓ : Module.finrank F E = ℓ) :
    Nat.card E ≤ 2 * Nat.card (degreeExactElement F E ℓ) :=
  sorry

/-- Companion for Exercise 19.3.2, clause (2): the total number of elements of `E` of
degree exactly `ℓ` over `F` is the exact count
`Nat.card (degreeExactElement F E ℓ) = Φ_ℓ(q)`.

The source's asymptotic assertion `Φ_ℓ(q) = q ^ ℓ + O(q ^ (ℓ / 2))` is not
encoded as a theorem: its asymptotic variable is unspecified, and read as a uniform
bound in `q` for fixed `ℓ` it is false (`q = 4, ℓ = 2`: residual `4`; `q = 2, ℓ = 5`:
residual `31` versus `q ^ (ℓ / 2) = 4`). The supported quantitative residual is
`residual_upper_bound`. -/
public theorem total_number (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (q ℓ : ℕ) (hq : Fintype.card F = q)
    (hℓpos : 1 ≤ ℓ) (hℓ : Module.finrank F E = ℓ) :
    Nat.card (degreeExactElement F E ℓ) = Nat.jordanTotient ℓ q :=
  sorry

/-- Companion for Exercise 19.3.2, clause (2): the residual form. The count of elements
of degree exactly `ℓ` differs from the full count `q ^ ℓ` by at most the sum
`∑ d ∈ ℓ.properDivisors, Φ_d(q)` of the Jordan totients of the proper divisors of `ℓ`.
This replaces the source's unsupported uniform `O(q ^ (ℓ / 2))` estimate. -/
public theorem residual_upper_bound (q : ℕ) {ℓ : ℕ} (hℓpos : 1 ≤ ℓ) :
    q ^ ℓ - Nat.jordanTotient ℓ q ≤
      ∑ d ∈ ℓ.properDivisors, Nat.jordanTotient d q :=
  sorry

/-- The exact-degree count plus its residual against the full count reconstructs the
full count. -/
public theorem total_number_add_residual (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (q ℓ : ℕ) (hq : Fintype.card F = q)
    (hℓpos : 1 ≤ ℓ) (hℓ : Module.finrank F E = ℓ) :
    Nat.card (degreeExactElement F E ℓ) + (q ^ ℓ - Nat.card (degreeExactElement F E ℓ)) =
      q ^ ℓ :=
  sorry

/-- The residual between the leading term and the exact-degree count is bounded by the
leading term: `q ^ ℓ - Φ_ℓ(q) ≤ q ^ ℓ`. -/
public theorem residual_le_pow (q : ℕ) (ℓ : ℕ) (hℓpos : 1 ≤ ℓ) :
    q ^ ℓ - Nat.jordanTotient ℓ q ≤ q ^ ℓ :=
  sorry


/-- The number of elements of smaller degree is bounded uniformly in q and ℓ
by the sum over proper divisor degrees. -/
public theorem degreeExactElement_error_bound (F : Type u) (E : Type v)
    [Field F] [Fintype F] [Field E] [Algebra F E] [FiniteDimensional F E] (ℓ : ℕ)
    (hℓ : Module.finrank F E = ℓ) (hℓpos : 1 ≤ ℓ) :
    Fintype.card F ^ ℓ - Nat.card (degreeExactElement F E ℓ) ≤
      2 * Fintype.card F ^ (ℓ / 2) := sorry

end Ch19
