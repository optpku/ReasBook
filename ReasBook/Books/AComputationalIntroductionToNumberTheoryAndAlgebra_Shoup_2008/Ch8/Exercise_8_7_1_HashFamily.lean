/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Hash families and pairwise independence

Vocabulary for the hash-function notion of §8.7: a hash function is a function
`Φ : R → S → T` from a finite key set `R` and a finite input set `S` to a finite target set `T`,
and a hash family is indexed by its key type `R`.

A family is *pairwise independent* when, for every two distinct inputs `s ≠ s'`, the pair
`(Φ r s, Φ r s')` is uniformly distributed over `T × T` as `r` ranges over `R`. In the finite
counting language of the source this says that each value pair `(t, t')` is attained by exactly
`|R| / |T|^2` keys, expressed here without division as the law
`|T|^2 * #(pairFiber Φ s s' t t') = |R|`.

The pair fiber `pairFiber` is the concrete `Finset` of keys witnessing a prescribed value pair;
it is the honest data owner of the count, and `IsPairwiseIndependent` is the reusable predicate
constraining it.
-/

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}

/-- The fiber of a hash family `Φ : R → S → T` at a prescribed value pair: the set of keys `r`
with `Φ r s = t` and `Φ r s' = t'`. This is the concrete data whose cardinality the pairwise
independence law controls. -/
def pairFiber (Φ : R → S → T) [Fintype R] [DecidableEq T] (s s' : S) (t t' : T) : Finset R :=
  (Finset.univ : Finset R).filter (fun r ↦ Φ r s = t ∧ Φ r s' = t')

/-- Membership specification for `pairFiber`: a key `r` is counted exactly when it maps `s` to `t`
and `s'` to `t'`. -/
theorem mem_pairFiber {Φ : R → S → T} [Fintype R] [DecidableEq T] {s s' : S} {t t' : T}
    {r : R} : r ∈ pairFiber Φ s s' t t' ↔ Φ r s = t ∧ Φ r s' = t' :=
  sorry

/-- A hash family `Φ : R → S → T` is pairwise independent when, for all distinct inputs `s ≠ s'`
and all value pairs `(t, t')`, exactly `|R| / |T|^2` keys realize that value pair. Written without
division, the counting law is `|T|^2 * #(pairFiber Φ s s' t t') = |R|`. -/
def IsPairwiseIndependent (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T] : Prop :=
  ∀ s s' : S, s ≠ s' → ∀ t t' : T,
    (Fintype.card T) ^ 2 * (pairFiber Φ s s' t t').card = Fintype.card R

/-- Specification of `IsPairwiseIndependent`: it unfolds to the raw joint-uniform counting
condition, the form in which the source (§8.7) states pairwise independence. -/
theorem isPairwiseIndependent_iff (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T] :
    IsPairwiseIndependent Φ ↔ ∀ s s' : S, s ≠ s' → ∀ t t' : T,
      (Fintype.card T) ^ 2 * (pairFiber Φ s s' t t').card = Fintype.card R :=
  sorry

/-- The hash function of the source: for keys `r : I_{m²}^{×(ℓ+1)}` and inputs
`s : I_m^{×ℓ}` (spelled `Fin (ℓ + 1) → Fin (m ^ 2)` and `Fin ℓ → Fin m`), the value
`Φ_r(s)` is the high block `⌊((r 0 + ∑ i, r (i+1) * s i) mod m^2) / m⌋` of the modulo-linear
combination, packaged as an element of `Fin m`. -/
def phi (m ℓ : ℕ) [NeZero m] (r : Fin (ℓ + 1) → Fin (m ^ 2)) (s : Fin ℓ → Fin m) : Fin m :=
  Fin.ofNat m (((r 0).val + ∑ i : Fin ℓ, (r i.succ).val * (s i).val) % m ^ 2 / m)

/-- Value formula for `phi`: reading the `Fin m` value as a natural number recovers the source's
floor expression `⌊((r 0 + ∑ i, r (i+1) * s i) mod m^2) / m⌋`. -/
theorem phi_val (m ℓ : ℕ) [NeZero m] (r : Fin (ℓ + 1) → Fin (m ^ 2)) (s : Fin ℓ → Fin m) :
    (phi m ℓ r s).val = ((r 0).val + ∑ i : Fin ℓ, (r i.succ).val * (s i).val) % m ^ 2 / m :=
  sorry

end HashFamily
