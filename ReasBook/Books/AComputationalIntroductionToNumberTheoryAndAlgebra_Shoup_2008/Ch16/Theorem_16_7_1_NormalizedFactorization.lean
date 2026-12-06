/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Data.Multiset.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Normalized monic factorizations of polynomials over a field

Source vocabulary for the unique factorization of a nonzero polynomial `f ∈ F[X]` into distinct
monic irreducibles with positive multiplicities. An entry `(p, e)` of a monic factorization of `f`
satisfies `Polynomial.NormalizedMonicFactorization f (p, e)`; the distinctness of the factors is
carried by `Nodup` on the multiset of polynomial factors `NormalizedFactorsEntry.factors s`.

The canonical owner of such factorizations is mathlib's multiset
`UniqueFactorizationMonoid.normalizedFactors f`. `NormalizedFactorsEntry.canonical f` pairs each
normalized factor with its multiplicity, and the source-facing target states that a duplicate-free
multiset of entries multiplying back to `f` is exactly the canonical multiset.
-/

open Polynomial UniqueFactorizationMonoid

public section

variable {F : Type u} [Field F]

/-- An entry `(p, e)` of a monic factorization of `f`: `p` is a monic irreducible divisor of `f`
occurring with positive exponent `e`. -/
public def NormalizedMonicFactorization (f : Polynomial F) (p : Polynomial F × ℕ) : Prop :=
  p.1.Monic ∧ Irreducible p.1 ∧ 0 < p.2 ∧ p.1 ∣ f

/-- The defining specification of `NormalizedMonicFactorization`. -/
theorem normalizedMonicFactorization_iff (f : Polynomial F) (p : Polynomial F × ℕ) :
    NormalizedMonicFactorization f p ↔
      p.1.Monic ∧ Irreducible p.1 ∧ 0 < p.2 ∧ p.1 ∣ f := Iff.rfl

/-- The multiset of polynomial factors of a multiset of exponent pairs, forgetting exponents. -/
@[expose] public def NormalizedFactorsEntry.factors (s : Multiset (Polynomial F × ℕ)) :
    Multiset (Polynomial F) :=
  s.map fun q ↦ q.1

/-- The multiplicity of a polynomial `p` in a multiset `s` of exponent pairs, that is, the
exponent of `p` in `∏ q ∈ s, q.1 ^ q.2`. -/
public def NormalizedFactorsEntry.exponent [DecidableEq F]
    (s : Multiset (Polynomial F × ℕ)) (p : Polynomial F) : ℕ :=
  ((s.filter (fun q ↦ q.1 = p)).map Prod.snd).sum

/-- The canonical exponent pairs of a nonzero `f`: each monic irreducible factor of `f`, read off
from `normalizedFactors f`, paired with its multiplicity. Its factors are distinct by
construction. -/
public noncomputable def NormalizedFactorsEntry.canonical [DecidableEq F]
    (f : Polynomial F) : Multiset (Polynomial F × ℕ) :=
  (normalizedFactors f).dedup.map fun p ↦ (p, (normalizedFactors f).count p)

/-- Each monic factor appears once in the canonical list, with its multiplicity
stored separately. For example, the entry list of `X^2` has one pair `(X, 2)`. -/
theorem canonical_factors_eq_dedup_normalizedFactors [DecidableEq F] (f : Polynomial F) :
    NormalizedFactorsEntry.factors (NormalizedFactorsEntry.canonical f) =
      (normalizedFactors f).dedup := by
  rw [NormalizedFactorsEntry.factors, NormalizedFactorsEntry.canonical, Multiset.map_map]
  simp

/-- Membership of an exponent pair in the canonical factorization is membership of its
polynomial in `normalizedFactors f`, with the exponent given by the multiplicity. -/
theorem mem_canonical_iff [DecidableEq F] (f : Polynomial F) (p : Polynomial F) (e : ℕ) :
    (p, e) ∈ NormalizedFactorsEntry.canonical f ↔
      p ∈ normalizedFactors f ∧ (normalizedFactors f).count p = e := by
  classical
  simp only [NormalizedFactorsEntry.canonical, Multiset.mem_map, Multiset.mem_dedup, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

/-- Every normalized factor of a polynomial over a field is monic: it is the normalized copy of an
irreducible, and the canonical field-polynomial normalization chooses the leading coefficient. -/
theorem monic_of_mem_normalizedFactors [DecidableEq F] {f q : Polynomial F} (hf : f ≠ 0)
    (hq : q ∈ normalizedFactors f) : q.Monic := by
  rw [normalizedFactors] at hq
  obtain ⟨r, hr, hnorm⟩ := Multiset.mem_map.mp hq
  rw [← hnorm]
  exact Polynomial.monic_normalize (ne_zero_of_dvd_ne_zero hf (dvd_of_mem_factors hr))

/-- The canonical entry multiset of a nonzero `f` is duplicate-free in its polynomial factors, and
every entry satisfies the source-shaped predicate. -/
theorem canonical_normalizedFactorsEntry [DecidableEq F]
    (f : Polynomial F) (hf : f ≠ 0) :
    (NormalizedFactorsEntry.factors (NormalizedFactorsEntry.canonical f)).Nodup ∧
      ∀ p ∈ NormalizedFactorsEntry.canonical f, NormalizedMonicFactorization f p := by
  classical
  refine ⟨?_, ?_⟩
  · rw [canonical_factors_eq_dedup_normalizedFactors]
    exact Multiset.nodup_dedup _
  · rintro ⟨q, e⟩ hp
    rw [mem_canonical_iff] at hp
    refine ⟨monic_of_mem_normalizedFactors hf hp.1, irreducible_of_normalized_factor q hp.1,
      by simpa [hp.2] using Multiset.count_pos.mpr hp.1, dvd_of_mem_normalizedFactors hp.1⟩

/-- For nonzero `f`, the canonical exponent pairs multiply, after scaling by the leading
coefficient, back to `f`: `f = C f.leadingCoeff * ∏ p in s, p.1 ^ p.2`, where `s` is the canonical
pairing of `normalizedFactors f` with its multiplicities. -/
theorem canonical_normalizedFactorsEntry_prod [DecidableEq F]
    (f : Polynomial F) (hf : f ≠ 0) :
    C f.leadingCoeff *
        ((NormalizedFactorsEntry.canonical f).map fun p ↦ p.1 ^ p.2).prod = f := by
  rw [NormalizedFactorsEntry.canonical]
  rw [Multiset.map_map]
  change C f.leadingCoeff *
    (∏ p ∈ (normalizedFactors f).toFinset, p ^ (normalizedFactors f).count p) = f
  rw [← Finset.prod_multiset_count]
  exact Polynomial.leadingCoeff_mul_prod_normalizedFactors f

end
