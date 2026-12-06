/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.NumDen

/-!
# Definition 16.7.5: lowest terms for rational functions

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 452.



Translation. `F(X)` is mathlib's `RatFunc F` and the fraction `g/h` is written through the canonical
algebra map `Polynomial F → F⟮X⟯`. The "lowest terms" condition `gcd(g₀, h₀) = 1` is rendered by
mathlib's `IsRelPrime` (every common divisor is a unit), the chapter convention for gcds of an
integral domain set out in `Ch16/Definition_16_17_2.lean`. "Unique up to multiplication by units"
is `Associated`. The canonical reduced representative already exists in mathlib
(`RatFunc.num`, `RatFunc.denom` and, more generally, `IsFractionRing.num`, `IsFractionRing.den`
with `IsFractionRing.num_den_reduced` and `IsFractionRing.num_den_unique`, specialized to
`A = Polynomial F`, `K = F⟮X⟯`), so no competing reduced-fraction object is introduced here; the
two clauses of the source are stated directly in terms of `g, h ∈ F[X]` and the fraction
`g/h ∈ F(X)`.
-/

public section

open Polynomial RatFunc IsFractionRing

variable {F : Type u} [Field F]

namespace RatFunc

/-- The "lowest terms" condition on a pair of polynomials `g h ∈ F[X]`: the denominator is nonzero
and `g` and `h` are relatively prime, i.e. `gcd(g, h) = 1` in the chapter sense (`IsRelPrime`,
every common divisor is a unit). This names the shared vocabulary of the two clauses of
Definition 16.7.5. -/
def IsReducedFraction (g h : Polynomial F) : Prop := h ≠ 0 ∧ IsRelPrime g h

/-- Specification of `RatFunc.IsReducedFraction`: a pair `g h ∈ F[X]` is in lowest terms exactly
when `h ≠ 0` and `IsRelPrime g h`. -/
theorem isReducedFraction_iff (g h : Polynomial F) :
    IsReducedFraction g h ↔ h ≠ 0 ∧ IsRelPrime g h :=
  sorry

/-- **Definition 16.7.5 (1)** (existence of a reduced representation). Every rational function
`g/h ∈ F(X)` with `h ≠ 0` can be written in lowest terms: there exist `g₀ h₀ ∈ F[X]` with
`h₀ ≠ 0`, `gcd(g₀, h₀) = 1` (rendered as `IsRelPrime g₀ h₀`), and `g/h = g₀/h₀` in `F(X)`. -/
theorem exists_reduced_fraction (g h : Polynomial F) (hh : h ≠ 0) :
    ∃ g₀ h₀ : Polynomial F, h₀ ≠ 0 ∧ IsRelPrime g₀ h₀ ∧
      algebraMap (Polynomial F) F⟮X⟯ g / algebraMap (Polynomial F) F⟮X⟯ h =
        algebraMap (Polynomial F) F⟮X⟯ g₀ / algebraMap (Polynomial F) F⟮X⟯ h₀ :=
  sorry

/-- **Definition 16.7.5 (2)** (uniqueness up to units). If `g₀/h₀` and `g₁/h₁` are two lowest-terms
presentations of the same rational function `g/h ∈ F(X)`, then they agree up to multiplication by
units: `Associated g₀ g₁` and `Associated h₀ h₁`. -/
theorem reduced_fraction_unique (g h g₀ h₀ g₁ h₁ : Polynomial F)
    (hh : h ≠ 0) (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0)
    (h₀₁ : IsRelPrime g₀ h₀) (h₁₁ : IsRelPrime g₁ h₁)
    (e₀ : algebraMap (Polynomial F) F⟮X⟯ g / algebraMap (Polynomial F) F⟮X⟯ h =
      algebraMap (Polynomial F) F⟮X⟯ g₀ / algebraMap (Polynomial F) F⟮X⟯ h₀)
    (e₁ : algebraMap (Polynomial F) F⟮X⟯ g / algebraMap (Polynomial F) F⟮X⟯ h =
      algebraMap (Polynomial F) F⟮X⟯ g₁ / algebraMap (Polynomial F) F⟮X⟯ h₁) :
    Associated g₀ g₁ ∧ Associated h₀ h₁ :=
  sorry

/-- The reduced numerator and denominator change by the same unit of `F[X]`
(PDF p. 452), represented by its nonzero constant. -/
theorem reduced_fraction_same_unit (g₀ h₀ g₁ h₁ : Polynomial F)
    (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0)
    (hc₀ : IsRelPrime g₀ h₀) (hc₁ : IsRelPrime g₁ h₁)
    (e : algebraMap (Polynomial F) F⟮X⟯ g₀ / algebraMap (Polynomial F) F⟮X⟯ h₀ =
      algebraMap (Polynomial F) F⟮X⟯ g₁ / algebraMap (Polynomial F) F⟮X⟯ h₁) :
    ∃ c : Fˣ, g₁ = C (c : F) * g₀ ∧ h₁ = C (c : F) * h₀ := sorry

/-- Companion spec for the canonical reduced representative: the numerator and denominator
`RatFunc.num`/`RatFunc.denom` of a rational function `x ∈ F(X)` are relatively prime, i.e. the
monic-normalized canonical fraction is in lowest terms. Specializes `IsFractionRing.num_den_reduced`
to `A = Polynomial F`, `K = F⟮X⟯`. -/
theorem num_den_reduced' (x : F⟮X⟯) :
    IsRelPrime (RatFunc.num x) (RatFunc.denom x) :=
  sorry

/-- Companion uniqueness spec: any lowest-terms pair `(n, d)` representing `x ∈ F(X)` is unique up
to units, matching the canonical `RatFunc.num`/`RatFunc.denom`. Specializes
`IsFractionRing.num_den_unique` to `A = Polynomial F`, `K = F⟮X⟯`, stated through the fraction
`n/d ∈ F(X)` rather than the `nonZeroDivisors` subtype. -/
theorem num_den_unique' (x : F⟮X⟯) (n d : Polynomial F) (hd : d ≠ 0)
    (pr : IsRelPrime n d)
    (h : algebraMap (Polynomial F) F⟮X⟯ n / algebraMap (Polynomial F) F⟮X⟯ d = x) :
    Associated (RatFunc.num x) n ∧ Associated (RatFunc.denom x) d :=
  sorry

end RatFunc

end

-- Canonical owners reused directly (no new declaration): the reduced-fraction API of a fraction
-- field of a UFD, the "up to units" relation, and the field-specific monic-normalized numerators.
#check IsFractionRing.num
#check IsFractionRing.den
#check IsFractionRing.mk'_num_den'
#check IsFractionRing.num_den_reduced
#check IsFractionRing.num_den_unique
#check IsRelPrime
#check Associated
#check RatFunc.num
#check RatFunc.denom
#check RatFunc.isCoprime_num_denom
#check Rat.isCoprime_num_den
