/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_1_Ipt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_6
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Proposition 20.1.2: minimal factors and the gcd family `gcd(X ^ (q^k) - X, f)`

For a monic `f ∈ F[X]` of degree `ℓ > 0` over a finite field `F` with `q = Fintype.card F`:

- `GcdTest.exists_factor_natDegree_le_of_not_irreducible` (clause (1)): a reducible `f` has a
  monic irreducible factor of degree `k` with `0 < k ≤ ⌊ℓ/2⌋`.
- `GcdTest.gcd_family_eq_one_iff_irreducible` (clause (2)): `f` is irreducible exactly when every
  `gcd(X ^ (q^k) - X, f)` for `k = 1, …, ⌊ℓ/2⌋` equals `1`.
- `GcdTest.gcd_modEq_family` (clause (3)): if `h ≡ X ^ (q^k) (mod f)` then
  `gcd(h - X, f) = gcd(X ^ (q^k) - X, f)`, so the test can be run on the reduced power `h`.

The gcd normal form `GcdTest.gcd_PowSubX` records the source's `gcd(X ^ (q^k) - X, f)`.
-/

open Polynomial

public section

universe u

namespace GcdTest

variable {F : Type u} [Field F] [Fintype F]

/-- `gcd(X ^ (q^k) - X, f)` for `q = Fintype.card F`, the gcd family of the source's
irreducibility test, in the canonical `EuclideanDomain` normal form of `F[X]`. -/
noncomputable def gcd_PowSubX (f : F[X]) (k : ℕ) : F[X] :=
  normalize (EuclideanDomain.gcd (X ^ (Fintype.card F ^ k) - X) f)

/-- Spec of `GcdTest.gcd_PowSubX`: it is the canonical gcd of `X ^ (q^k) - X` and `f`. -/
theorem gcd_PowSubX_def (f : F[X]) (k : ℕ) :
    gcd_PowSubX f k = normalize (EuclideanDomain.gcd (X ^ (Fintype.card F ^ k) - X) f) := sorry

/-- The product of the distinct monic factors of f whose degrees divide k. -/
theorem gcd_PowSubX_eq_factor_product (f : F[X]) (hf : f.Monic) (k : ℕ) (hk : 0 < k) :
    gcd_PowSubX f k =
      ∏ g ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter
        (fun g ↦ g.natDegree ∣ k), g := by sorry

/-- The normalized gcd with a monic polynomial is monic. -/
theorem gcd_PowSubX_monic (f : F[X]) (hf : f.Monic) (k : ℕ) : (gcd_PowSubX f k).Monic := sorry

/-- Companion of `GcdTest.gcd_PowSubX`: the source's test `gcd(X ^ (q^k) - X, f) = 1` is
equivalent to `X ^ (q^k) - X` and `f` being coprime. -/
theorem gcd_PowSubX_eq_one_iff_isCoprime (f : F[X]) (k : ℕ) :
    gcd_PowSubX f k = 1 ↔ IsCoprime (X ^ (Fintype.card F ^ k) - X) f := sorry

/-- Proposition 20.1.2 (1), source form: with `g` a monic irreducible factor of `f` of degree
`k ∈ (0, ⌊ℓ/2⌋]`, the source's gcd `gcd(X ^ (q^k) - X, f)` is not `1`. -/
theorem gcd_PowSubX_ne_one_of_factor (f : F[X]) {g : F[X]} (hg : g.Monic) (hirr : Irreducible g)
    (hdvd : g ∣ f) (hk : g.natDegree ∈ Finset.Ioc 0 (f.natDegree / 2)) :
    gcd_PowSubX f g.natDegree ≠ 1 := sorry

/-- Proposition 20.1.2 (2). For a monic `f` of degree `ℓ > 0`, `f` is irreducible exactly when
`gcd(X ^ (q^k) - X, f) = 1` for every positive integer `k` up to `⌊ℓ/2⌋`. -/
theorem gcd_family_eq_one_iff_irreducible (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    (∀ k ∈ Finset.Ioc 0 (f.natDegree / 2), gcd_PowSubX f k = 1) ↔ Irreducible f := sorry

/-- Proposition 20.1.2 (3). If `h ≡ X ^ (q^k) (mod f)` then
`gcd(h - X, f) = gcd(X ^ (q^k) - X, f)`: `h - X` and `X ^ (q^k) - X` differ by a multiple
of `f`, so their gcds with `f` agree. -/
theorem gcd_modEq_family {f h : F[X]} (k : ℕ)
    (hmod : f ∣ (h - X) - (X ^ (Fintype.card F ^ k) - X)) :
    normalize (EuclideanDomain.gcd (h - X) f) = gcd_PowSubX f k := sorry

section

/-- Proposition 20.1.2 (1). If a monic `f` of degree `ℓ > 0` is not irreducible, it has a monic
irreducible factor `g` of degree `k` with `0 < k ≤ ⌊ℓ/2⌋`; choosing a factor of minimal degree
gives the source's `k ≤ ℓ/2`. -/
theorem exists_factor_natDegree_le_of_not_irreducible (f : F[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hirr : ¬ Irreducible f) :
    ∃ g : F[X],
      g.Monic ∧ Irreducible g ∧ g ∣ f ∧ g.natDegree ∈ Finset.Ioc 0 (f.natDegree / 2) := sorry

end

end GcdTest

end
