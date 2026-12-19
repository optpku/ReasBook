/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_FactorProduct
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Instances

public section

/-!
# Definition 2.1.1: multiplicative functions in `r` variables

The predicate `MultiplicativeTuple.IsMultiplicative` and its companion API live
in `Ch2/Definition_2_1_1_Multiplicative.lean`, the coordinatewise factor
construction `MultiplicativeTuple.prodOfFactor` in
`Ch2/Definition_2_1_1_FactorProduct.lean`, and the concrete delta example in
`Ch2/Definition_2_1_1_Instances.lean`.

For `r : ℕ` and `f : (Fin r → ℕ) → ℂ`, the predicate `IsMultiplicative f` holds
when `f` is not identically zero on positive tuples and satisfies
`f (m₁n₁, …, mᵣnᵣ) = f (m₁, …, mᵣ) * f (n₁, …, nᵣ)` for positive tuples whose
coordinate products satisfy `Nat.gcd (m₁⋯mᵣ) (n₁⋯nᵣ) = 1`.  The companion API
provides:

- `isMultiplicative_iff`, `IsMultiplicative.ne_zero`, and
  `IsMultiplicative.map_mul_of_coprime` exposing the defining clauses;
- `IsMultiplicative.map_one`, recovering `f (1, …, 1) = 1` for `1 ≤ r`;
- `PrimePowerDeterminationStatement`, stating positive-domain determination
  by common-prime exponent tuples, including zero exponent entries;
- `map_mul`, closure under the pointwise product `pointwiseMul`;
- `ofArithmeticFunction_isMultiplicative_iff`, the degree-one bridge to
  `ArithmeticFunction.IsMultiplicative`.

The final sentence of the source is the theorem `prodOfFactor_isMultiplicative`
below: the coordinatewise factor product `(n₁, …, nᵣ) ↦ f₁ n₁ ⋯ f₁ nᵣ` of a
one-variable multiplicative `f₁` is multiplicative.
-/

namespace MultiplicativeTuple

open scoped ArithmeticFunction

/-- Definition 2.1.1. If `f₁` is a multiplicative function in one variable, then
the `r`-variable function `f(n₁, …, nᵣ) = f₁ n₁ ⋯ f₁ nᵣ`, given by `prodOfFactor`,
is multiplicative.  At `r = 0` the product is the empty product, which is
constantly `1` and hence multiplicative, so no positivity of `r` is needed. -/
public theorem prodOfFactor_isMultiplicative {r : ℕ} {f₁ : ArithmeticFunction ℂ}
    (hf₁ : ArithmeticFunction.IsMultiplicative f₁) :
    IsMultiplicative (prodOfFactor r f₁)  := by
  refine ⟨⟨tupleOne r, by simp [PositiveTuple], ?_⟩, ?_⟩
  · simp [prodOfFactor, hf₁.map_one]
  · intro m n hm hn hc
    have hcoord (i : Fin r) : Nat.Coprime (m i) (n i) :=
      Nat.coprime_fintype_prod_right_iff.mp
        (Nat.coprime_fintype_prod_left_iff.mp hc i) i
    simp only [prodOfFactor, coordinatewiseMul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ hf₁.map_mul_of_coprime (hcoord i))

end MultiplicativeTuple
