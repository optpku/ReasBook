/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Exercise 19.4.4: factorization of an irreducible polynomial over a finite extension

The source (numbered EXERCISE 19.9 in the text) states: let `F` be a finite field and
`f ∈ F[X]` monic irreducible of degree `k`. Let `E` be an extension of degree `ℓ` over
`F`. Then over `E`, `f` factors as the product of `d = gcd(k, ℓ)` distinct monic
irreducible polynomials, each of degree `k/d`.

The factorization is recorded by the canonical multiset of normalized factors
`normalizedFactors (f.map (algebraMap F E))` in `E[X]`. The hypotheses `hf_monic` and
`hf_irred` make the degree `k` exactly `natDegree f`, and `hℓ : Module.finrank F E = ℓ`
fixes the extension degree.
-/

public section

open Polynomial UniqueFactorizationMonoid

universe u

namespace Ch19.Exercise_19_4_4

variable {F : Type u} {E : Type u} [Field F] [Finite F] [Field E] [Algebra F E]
  [FiniteDimensional F E]

/-- The canonical factorization of `f` after mapping to `E[X]`, as the multiset of
normalized factors. -/
noncomputable def mappedFactors (f : F[X]) : Multiset E[X] := by
  classical
  exact UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap F E))

/-- Exercise 19.4.4 (1): let `F` be a finite field, `f ∈ F[X]` monic irreducible of
degree `k = natDegree f`, and `E` an extension of `F` of degree `ℓ`. Then `f` has exactly
`d = Nat.gcd k ℓ` distinct monic irreducible factors over `E`. (The source PDF numbers
this exercise 19.9.) -/
theorem card_mappedFactors (f : F[X]) (ℓ : ℕ) (hℓ : Module.finrank F E = ℓ)
    (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    (mappedFactors (E := E) f).card = Nat.gcd (natDegree f) ℓ :=
  sorry

/-- Exercise 19.4.4 (2): the `d = Nat.gcd k ℓ` monic irreducible factors of `f` over `E`
are pairwise distinct, i.e. `mappedFactors (E := E) f` has no repeated entries. -/
theorem nodup_mappedFactors (f : F[X]) (ℓ : ℕ) (hℓ : Module.finrank F E = ℓ)
    (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    (mappedFactors (E := E) f).Nodup :=
  sorry

/-- Exercise 19.4.4 (3): every factor of the factorization of `f` over `E` is monic and
irreducible. -/
theorem irreducible_of_mem_mappedFactors (f : F[X]) (ℓ : ℕ)
    (hℓ : Module.finrank F E = ℓ) (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    ∀ g : E[X], g ∈ mappedFactors (E := E) f → g.Monic ∧ Irreducible g :=
  sorry

/-- Exercise 19.4.4 (4): each factor of `f` over `E` has degree `k/d`, where
`k = natDegree f` and `d = Nat.gcd k ℓ`. -/
theorem natDegree_of_mem_mappedFactors (f : F[X]) (ℓ : ℕ)
    (hℓ : Module.finrank F E = ℓ) (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    ∀ g : E[X], g ∈ mappedFactors (E := E) f →
      natDegree g = natDegree f / Nat.gcd (natDegree f) ℓ :=
  sorry

/-- Companion bridge: `f` over `E` is the product of its `d` monic irreducible factors,
i.e. the normalized factorization of `f.map (algebraMap F E)` multiplies back to the
mapped polynomial. -/
theorem mappedFactors_prod (f : F[X]) (ℓ : ℕ) (hℓ : Module.finrank F E = ℓ)
    (hf_monic : f.Monic) (hf_irred : Irreducible f) :
    (mappedFactors (E := E) f).prod = f.map (algebraMap F E) :=
  sorry

end Ch19.Exercise_19_4_4
