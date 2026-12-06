/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_5

/-!
# Theorem 7.4.6: a degree-`k` polynomial has at most `k` distinct roots

Shoup, §7.2.3 "Polynomial evaluation" (source Theorem 7.14):

> Let `D` be an integral domain, and suppose that `g ∈ D[X]`, with `deg(g) = k ≥ 0`. Then `g` has
> at most `k` distinct roots.

The source counts distinct roots, so the root collection is a `Finset D` of distinct elements (or,
for nonzero `g`, the set `{x : D | g.IsRoot x}`), never a `Multiset` with multiplicity. The
hypothesis
`deg(g) = k ≥ 0` already excludes the zero polynomial; mathlib's `ℕ`-valued `natDegree` is the
canonical owner of that branch, and the blanket finite-set bound `#s ≤ g.natDegree` additionally
covers `g = 0`, where there are no roots (`#s ≤ 0`).

Mathlib owns the engine, `Polynomial.card_le_degree_of_subset_roots`, but only with a subset
witness into `p.roots`; the main labeled declaration below is the source-faithful hypothesis form
over an explicit finite root set, together with the reuse bridge
`theorem_7_4_6_card_le_natDegree_of_subset_roots`. The extension-algebra version is not restated as
a declaration; it is recorded as a provenance `#check` line for `Polynomial.ncard_rootSet_le`. All
theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

open Polynomial Finset

namespace Ch7

/-- Theorem 7.4.6. Let `D` be an integral domain, `g ∈ D[X]`, and `s : Finset D` a finite set of
distinct elements, each of which is a root of `g`. Then `#s ≤ g.natDegree`:

`(∀ x ∈ s, g.IsRoot x) → #s ≤ g.natDegree`.

For nonzero `g` with `deg(g) = k`, this says that `g` has at most `k` distinct roots; at `g = 0`
both sides collapse to `#s = 0`. -/
theorem theorem_7_4_6_card_le_natDegree {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (hg : g ≠ 0) (s : Finset D) (hroot : ∀ x ∈ s, g.IsRoot x) :
    #s ≤ g.natDegree :=
  by
    classical
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hg] using hroot x hx

/-- Theorem 7.4.6 (reuse bridge). For a nonzero `g ∈ D[X]` over an integral domain and a finite set
`s : Finset D` of distinct roots of `g`, the root hypothesis is exactly a subset witness for
mathlib's `Polynomial.roots`, so mathlib's `Polynomial.card_le_degree_of_subset_roots` gives
`#s ≤ g.natDegree`. -/
theorem theorem_7_4_6_card_le_natDegree_of_subset_roots {D : Type u} [CommRing D] [IsDomain D]
    {g : Polynomial D} (hg : g ≠ 0) {s : Finset D} (hroot : ∀ x ∈ s, g.IsRoot x) :
    #s ≤ g.natDegree :=
  Polynomial.card_le_degree_of_subset_roots
    (fun x hx ↦ (Polynomial.mem_roots hg).2 (hroot x hx))

/-- Theorem 7.4.6 (degree form). Let `D` be an integral domain and `g ∈ D[X]` with `deg(g) = k ≥ 0`;
this condition already forces `g ≠ 0`. Then every finite set of distinct roots of `g` has at most
`k` elements:
`(∀ x ∈ s, g.IsRoot x) → #s ≤ k`. -/
theorem theorem_7_4_6_card_le_degree {D : Type u} [CommRing D] [IsDomain D]
    {g : Polynomial D} (k : ℕ) (hdeg : g.degree = (k : WithBot ℕ)) {s : Finset D}
    (hroot : ∀ x ∈ s, g.IsRoot x) :
    #s ≤ k :=
  by
    classical
    have hg : g ≠ 0 := by
      intro h
      simp [h] at hdeg
    have hk : g.natDegree = k := by
      simpa [Polynomial.degree_eq_natDegree hg] using hdeg
    rw [← hk]
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hg] using hroot x hx

/-- Theorem 7.4.6 (set form in `D`). Let `D` be an integral domain and `g ∈ D[X]` a nonzero
polynomial. Then the set `{x : D | g.IsRoot x}` of distinct roots of `g` lying in `D` itself has
cardinality at most `g.natDegree`: `Set.ncard {x : D | g.IsRoot x} ≤ g.natDegree`. -/
theorem theorem_7_4_6_ncard_isRoot_le {D : Type u} [CommRing D] [IsDomain D]
    {g : Polynomial D} (hg : g ≠ 0) :
    Set.ncard {x : D | g.IsRoot x} ≤ g.natDegree :=
  by
    classical
    have hs : {x : D | g.IsRoot x} = (g.roots.toFinset : Set D) := by
      ext x
      simp [Polynomial.mem_roots hg]
    rw [hs, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g)

end Ch7

end

#check @Polynomial.card_le_degree_of_subset_roots
#check @Polynomial.mem_roots
#check @Polynomial.rootSet
#check @Polynomial.IsRoot
#check @Polynomial.roots
#check @Polynomial.degree_eq_iff_natDegree_eq
#check @Polynomial.ncard_rootSet_le
#check @Ch7.theorem_7_4_5_roots_iff_prod_dvd
#check @Ch7.theorem_7_4_6_card_le_natDegree
#check @Ch7.theorem_7_4_6_card_le_natDegree_of_subset_roots
#check @Ch7.theorem_7_4_6_card_le_degree
#check @Ch7.theorem_7_4_6_ncard_isRoot_le
