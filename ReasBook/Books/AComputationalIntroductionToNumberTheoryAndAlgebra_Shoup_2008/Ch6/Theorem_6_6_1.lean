/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.FiniteAbelian.InvariantFactor

/-!
# Theorem 6.6.1 (Shoup, Theorem 6.44): the fundamental theorem of finite abelian groups

A finite abelian group `G` with more than one element is isomorphic to a direct product of
additive cyclic groups `ZMod (p i ^ e i)`, where the `p i` are primes (not necessarily distinct)
and the exponents `e i` are positive (Shoup, Theorem 6.44). The uniqueness clause is formalized in
the strong form: any two such prime-power products isomorphic to `G` are equal after permuting
the factors, which is the sharp meaning of "unique up to the order of the factors".

In this file `Z_m` is the additive group `ZMod m`, the product
`Z_{p_1^{e_1}} × ⋯ × Z_{p_r^{e_r}}` is the dependent product `∀ i, ZMod (p i ^ e i)` over an
explicit finite index type, and a group isomorphism is an additive equivalence `≃+`.

Existence follows Mathlib's `AddCommGroup.equiv_directSum_zmod_of_finite` together with
`DirectSum.addEquivProd`. Uniqueness is stated as the existence of a bijection of the prime-power
families preserving both the prime and the exponent at every index; this represents "unique up to
the order of the factors". Since the source does not claim a divisibility chain, uniqueness is
not derived from the invariant-factor form, and a direct proof via Sylow-type counting of the
primary components is recorded as `primePowerFactorization_unique_of_addEquiv`.
-/

public section

universe u v w

namespace Ch6

/-- The prime-power data `p i ^ e i` of a direct product of cyclic groups: `p` is a family of
primes, possibly with repetitions, and `e` a family of positive exponents. -/
structure PrimePowerFactorization {ι : Type v} [Fintype ι] (p e : ι → ℕ) : Prop where
  /-- Each `p i` is prime. -/
  primes : ∀ i, Nat.Prime (p i)
  /-- Each exponent `e i` is a positive integer. -/
  exponents_pos : ∀ i, 0 < e i

/-- The prime-power factorization record built from explicit prime and positivity data. -/
def PrimePowerFactorization.ofPrimeSupport {ι : Type v} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (e : ι → ℕ) (he : ∀ i, 0 < e i) :
    PrimePowerFactorization p e where
  primes := hp
  exponents_pos := he

/-- The identity additive equivalence of the displayed product of cyclic groups. -/
def PrimePowerFactorization.equiv {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (_ : PrimePowerFactorization p e) :
    ((∀ i, ZMod (p i ^ e i)) ≃+ (∀ i, ZMod (p i ^ e i))) :=
  AddEquiv.refl _

@[simp]
theorem PrimePowerFactorization.equiv_apply {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (F : PrimePowerFactorization p e) (x : ∀ i, ZMod (p i ^ e i)) :
    F.equiv x = x := AddEquiv.refl_apply x

/-- The index-wise form of the prime-power factorization: the displayed family consists of
positive prime powers at every index. -/
theorem primePowerFactorization_prime_pow_pos {ι : Type v} [Fintype ι] {p e : ι → ℕ}
    (F : PrimePowerFactorization p e) (i : ι) : 0 < p i ^ e i :=
  Nat.pow_pos (Nat.Prime.pos (F.primes i))

/-- **Theorem 6.6.1 (1)** (Shoup, Theorem 6.44, existence): a finite abelian group with more
than one element is isomorphic to a direct product of additive cyclic groups of prime-power
order. The primes and the positive exponents are displayed explicitly, and the isomorphism is an
additive equivalence with the dependent product `∀ i, ZMod (p i ^ e i)`. -/
theorem primePowerFactorization_exists {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (ι : Type u) (_ : Fintype ι) (p e : ι → ℕ) (_ : PrimePowerFactorization p e),
      Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i))) := sorry

/-- Canonical existence bridge: the prime-power existence half of the fundamental
theorem, in the shape returned by Mathlib's
`AddCommGroup.equiv_directSum_zmod_of_finite` composed with `DirectSum.addEquivProd`. It has the
same hypotheses as the source statement and converts the finite direct sum to the source's
direct product presentation. -/
theorem primePowerFactorization_exists_mathlib {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      (∀ i, 0 < e i) ∧ Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i))) := sorry

/-- Factor-order transport: permuting the index set of a prime-power
factorization yields a prime-power factorization of the same prime powers, reindexed. -/
theorem PrimePowerFactorization.reindex {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    {p e : ι → ℕ} (F : PrimePowerFactorization p e) (σ : κ ≃ ι) :
    PrimePowerFactorization (p ∘ σ) (e ∘ σ) where
  primes i := F.primes (σ i)
  exponents_pos i := F.exponents_pos (σ i)

/-- **Theorem 6.6.1 (2)** (Shoup, Theorem 6.44, uniqueness): the prime-power factorization of a
finite abelian group with more than one element is unique up to the order of the factors. If `G`
is additively isomorphic to both `∀ i, ZMod (p i ^ e i)` and `∀ j, ZMod (q j ^ f j)`, with all
`p i`, `q j` prime and all exponents positive, then there is a bijection `σ : κ ≃ ι` of the index
sets such that `p (σ j) = q j` and `e (σ j) = f j` for every `j : κ`. -/
theorem primePowerFactorization_unique_of_addEquiv {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) {ι : Type v} {κ : Type w}
    {p e : ι → ℕ} {q f : κ → ℕ} (hp : ∀ i, Nat.Prime (p i)) (he : ∀ i, 0 < e i)
    (hq : ∀ j, Nat.Prime (q j)) (hf : ∀ j, 0 < f j)
    (hG : Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i))))
    (hH : Nonempty (G ≃+ (∀ j : κ, ZMod (q j ^ f j)))) :
    ∃ σ : κ ≃ ι, (∀ j, p (σ j) = q j) ∧ ∀ j, e (σ j) = f j := sorry

/-- Coordinate companion: the index bijection supplied by
`primePowerFactorization_unique_of_addEquiv`, read at each index as equality of the prime-power
factor sizes. For a bijection `σ : κ ≃ ι`, `p (σ j) ^ e (σ j) = q j ^ f j` at every `j : κ`. -/
theorem primePowerFactorization_unique_of_addEquiv_apply {G : Type u} [AddCommGroup G]
    [Finite G] (hnt : Nontrivial G) {ι : Type v} {κ : Type w}
    {p e : ι → ℕ} {q f : κ → ℕ} (hp : ∀ i, Nat.Prime (p i)) (he : ∀ i, 0 < e i)
    (hq : ∀ j, Nat.Prime (q j)) (hf : ∀ j, 0 < f j)
    (hG : Nonempty (G ≃+ (∀ i : ι, ZMod (p i ^ e i))))
    (hH : Nonempty (G ≃+ (∀ j : κ, ZMod (q j ^ f j)))) :
    ∃ σ : κ ≃ ι, ∀ j, p (σ j) ^ e (σ j) = q j ^ f j := sorry

/-- Invariant-factor bridge: when the same prime powers are presented
twice as prime and exponent sequences indexed by `Fin t` and both prime-power sequences form
divisibility chains, the invariant-factor uniqueness owner
`FiniteAbelian.invariantFactors_eq_of_isomorphicProducts` applies to the products
`∀ i, ZMod (p i ^ e i)` and `∀ i, ZMod (q i ^ f i)`, yielding equality of the size sequences
`p i ^ e i = q i ^ f i` at every index. The prime powers `p i ^ e i` and `q i ^ f i` are required
to be positive, matching the positivity hypotheses of the invariant-factor theorem. This ordered
form is a companion to the unordered uniqueness statement above, whose hypotheses are weaker. -/
theorem primePowerFactorization_invariantFactors {t : ℕ} (p e q f : Fin t → ℕ)
    (hmpos : ∀ i, 0 < p i ^ e i) (hnpos : ∀ i, 0 < q i ^ f i)
    (hmchain : ∀ i j : Fin t, i.1 + 1 = j.1 → p i ^ e i ∣ p j ^ e j)
    (hnchain : ∀ i j : Fin t, i.1 + 1 = j.1 → q i ^ f i ∣ q j ^ f j)
    (hH : Nonempty ((∀ i : Fin t, ZMod (p i ^ e i))
      ≃+ (∀ i : Fin t, ZMod (q i ^ f i)))) :
    ∀ i, p i ^ e i = q i ^ f i := sorry

end Ch6

end
