/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_8_AlmostStronglyUniversal

/-!
# A polynomial-alphabet almost strongly universal family

For a prime `p` and a positive `ℓ`, the source takes `S = (ZMod p)^ℓ` in coordinates
`s = (s₁, …, s_ℓ)` and the key set `R = ZMod p × ZMod p` with keys `r = (r₀, r₁)`, and
defines `Φ_r(s) = r₀ + s₁ r₁ + ⋯ + s_ℓ r₁ ^ ℓ`. The family `{Φ_r}_{r ∈ R}` is asserted to be
`ℓ/p`-almost strongly universal from `S` to `ZMod p`.

The shift `i.val + 1` in `polynomialHash` is the zero-based `Fin ℓ` spelling of the exponents
`1, …, ℓ` in the source. The companion `polynomialHash_pairFiber` records the exact source fiber
event `r₀ = t - ∑ i, sᵢ r₁ ^ (i+1)` and `r₀ = t' - ∑ i, s'ᵢ r₁ ^ (i+1)`, i.e. a prescribed value
of `r₁` together with the forced value of `r₀`, so that the joint count is controlled by the
number of admissible slopes `r₁` in the prime field `ZMod p`.
-/

open scoped BigOperators

public section

namespace HashFamily

/-- The hash function `Φ_r` of `Exercise 8.57`: for the key `(r₀, r₁) : ZMod p × ZMod p` and the
input `(s₁, …, s_ℓ)`, the value is `r₀ + ∑ i, sᵢ * r₁ ^ (i.val + 1)`. -/
def polynomialHash (p ℓ : ℕ) (r : ZMod p × ZMod p) (s : Fin ℓ → ZMod p) : ZMod p :=
  r.1 + ∑ i : Fin ℓ, s i * r.2 ^ (i.val + 1)

/-- Value formula for `polynomialHash`: the source display
`Φ_(r₀,r₁)(s₁, …, s_ℓ) = r₀ + s₁ r₁ + ⋯ + s_ℓ r₁ ^ ℓ`. -/
theorem polynomialHash_apply (p ℓ : ℕ) (r : ZMod p × ZMod p) (s : Fin ℓ → ZMod p) :
    polynomialHash p ℓ r s = r.1 + ∑ i : Fin ℓ, s i * r.2 ^ (i.val + 1) :=
  sorry

/-- The concrete pair fiber of `polynomialHash`: for inputs `s`, `s'` and values `t`, `t'`, the
counted keys are exactly the `(r₀, r₁)` satisfying `r₀ = t - ∑ i, sᵢ r₁ ^ (i.val + 1)` and
`r₀ = t' - ∑ i, s'ᵢ r₁ ^ (i.val + 1)`, which forces
`∑ i, (sᵢ - s'ᵢ) r₁ ^ (i.val + 1) = t - t'`. -/
theorem polynomialHash_pairFiber (p ℓ : ℕ) [NeZero p] (s s' : Fin ℓ → ZMod p)
    (t t' : ZMod p) :
    pairFiber (polynomialHash p ℓ) s s' t t' =
      (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun r ↦
        r.1 = t - (∑ i : Fin ℓ, s i * r.2 ^ (i.val + 1)) ∧
        r.1 = t' - (∑ i : Fin ℓ, s' i * r.2 ^ (i.val + 1))) :=
  sorry

/-- `Exercise 8.57`, uniform-marginal clause: for the family `{Φ_r}_{r ∈ R}` of `polynomialHash`
with `p` prime, `ℓ > 0` and `R = ZMod p × ZMod p`, every value `Φ_r(s)` is uniform on `ZMod p`
as `r` ranges over `R`. -/
theorem polynomialHash_isUniformMarginal (p ℓ : ℕ) [NeZero p] (hp : p.Prime) (hℓ : 0 < ℓ) :
    IsUniformMarginal (polynomialHash p ℓ) :=
  sorry

/-- `Exercise 8.57`, joint-count clause: for `p` prime, `ℓ > 0` and distinct inputs
`s ≠ s'`, the joint fiber count satisfies the division-free `ℓ/p` bound
`|ZMod p| * #(pairFiber Φ s s' t t') ≤ (ℓ/p) * |ZMod p × ZMod p|`, i.e. at most `ℓ` admissible
slopes `r₁` for each value pair. -/
theorem polynomialHash_pairFiber_card_le (p ℓ : ℕ) [NeZero p] (hp : p.Prime) (hℓ : 0 < ℓ)
    (s s' : Fin ℓ → ZMod p) (hs : s ≠ s') (t t' : ZMod p) :
    (Fintype.card (ZMod p) : ℚ) * ((pairFiber (polynomialHash p ℓ) s s' t t').card : ℚ) ≤
      ((ℓ : ℚ) / p) * (Fintype.card (ZMod p × ZMod p) : ℚ) :=
  sorry

/-- Exercise 8.57 (source numbering; item `Exercise 8.7.11`): let `p` be a prime and `ℓ` a positive
integer, let `S = (ZMod p)^ℓ`, spelled `Fin ℓ → ZMod p`, and `R = ZMod p × ZMod p`. For each
`r = (r₀, r₁) ∈ R` define `Φ_r(s₁, …, s_ℓ) = r₀ + s₁ r₁ + ⋯ + s_ℓ r₁ ^ ℓ`, i.e.
`polynomialHash`. Then `{Φ_r}_{r ∈ R}` is an `ℓ/p`-almost strongly universal family of hash
functions from `S` to `ZMod p`. -/
theorem polynomialHash_isAlmostStronglyUniversal (p ℓ : ℕ) [NeZero p] (hp : p.Prime)
    (hℓ : 0 < ℓ) :
    IsAlmostStronglyUniversal (polynomialHash p ℓ) ((ℓ : ℚ) / p) :=
  sorry

end HashFamily

end
