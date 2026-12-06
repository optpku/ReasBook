/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Theorem 7.4.5: distinct roots and the product `∏ (X - xᵢ)`

Shoup, §7.2.3 "Polynomial evaluation" (source Theorem 7.13):

> Let `D` be an integral domain, and let `x₁, …, x_k` be distinct elements of `D`. Then for every
> polynomial `g ∈ D[X]`, the elements `x₁, …, x_k` are roots of `g` if and only if the polynomial
> `∏_{i=1}^{k} (X - xᵢ)` divides `g`.

The distinct family `x₁, …, x_k` is encoded as a `Finset D`, so distinctness is automatic and the
order of the product is irrelevant. The source quantifies over every `g ∈ D[X]` with no nonzeroness
hypothesis, and the statement is genuinely true at `g = 0` (every element is a root of `0`, and
`a ∣ 0` always); the main theorem below therefore keeps all `g`.

Mathlib owns the mathematical engine of this result, but only in `Multiset` form with a
`g ≠ 0` side condition:

* `Multiset.prod_X_sub_C_dvd_iff_le_roots : (hp : p ≠ 0) → (s.map fun a ↦ X - C a).prod ∣ p ↔
  s ≤ p.roots` is the canonical multiset Galois connection;
* `Polynomial.roots_prod_X_sub_C : (s : Finset R) → (s.prod fun a ↦ X - C a).roots = s.val` reads
  the `Finset` product through the roots carrier;
* `Polynomial.prod_multiset_X_sub_C_dvd` and `Polynomial.dvd_iff_isRoot` are the two one-way
  engines (the latter being the `k = 1` base case, source Theorem 7.12 / item `Theorem 7.4.4`).

Following the decision ladder, the source-faithful `Finset` iff over all `g` is the main labeled
declaration, its two directions are exposed as companions for hypothesis use, and the canonical
`Multiset` owner is reachable verbatim through a bridge companion. All theorem bodies are
`:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Theorem 7.4.5 (1). Let `D` be an integral domain and `s : Finset D` a finite set of distinct
elements of `D`. For every polynomial `g ∈ D[X]`, the elements of `s` are roots of `g` if and only
if the product `∏_{x ∈ s} (X - x)` divides `g`:

`(∀ x ∈ s, g.IsRoot x) ↔ (s.prod fun x ↦ X - C x) ∣ g`.

No `g ≠ 0` hypothesis is imposed: the source states the result for every `g`, and it holds at
`g = 0`. The canonical multiset owner `Multiset.prod_X_sub_C_dvd_iff_le_roots` is reached from this
`Finset` face via `Polynomial.roots_prod_X_sub_C` (see `theorem_7_4_5_multiset`). -/
theorem theorem_7_4_5_roots_iff_prod_dvd {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (s : Finset D) :
    (∀ x ∈ s, g.IsRoot x) ↔ (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g :=
  by
    classical
    constructor
    · intro h
      by_cases hg : g = 0
      · simp [hg]
      have hsub : s.val ≤ g.roots := (Multiset.le_iff_subset s.nodup).mpr fun x hx => (Polynomial.mem_roots hg).mpr (h x hx)
      exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hg s.val).mpr hsub
    · intro h x hx
      exact Polynomial.dvd_iff_isRoot.mp
        ((Finset.dvd_prod_of_mem (fun a => Polynomial.X - Polynomial.C a) hx).trans h)

/-- Theorem 7.4.5 (2). Forward direction: if every element of the finite set `s` is a root of
`g ∈ D[X]`, then `∏_{x ∈ s} (X - x)` divides `g`. This produces the divisibility hypothesis used
by later degree/root-count arguments. -/
theorem theorem_7_4_5_prod_dvd_of_roots {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (s : Finset D) (h : ∀ x ∈ s, g.IsRoot x) :
    (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g :=
  by
    classical
    by_cases hg : g = 0
    · simp [hg]
    have hsub : s.val ≤ g.roots := (Multiset.le_iff_subset s.nodup).mpr fun x hx => (Polynomial.mem_roots hg).mpr (h x hx)
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hg s.val).mpr hsub

/-- Theorem 7.4.5 (3). Backward direction (the source's "one direction is trivial"): if
`∏_{x ∈ s} (X - x)` divides `g ∈ D[X]`, then every element of `s` is a root of `g`. -/
theorem theorem_7_4_5_roots_of_prod_dvd {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (s : Finset D)
    (h : (s.prod fun x ↦ Polynomial.X - Polynomial.C x) ∣ g) :
    ∀ x ∈ s, g.IsRoot x :=
  by
    intro x hx
    exact Polynomial.dvd_iff_isRoot.mp
      (dvd_trans (Finset.dvd_prod_of_mem (fun a : D ↦ Polynomial.X - Polynomial.C a) hx) h)

/-- Theorem 7.4.5 (4). Bridge to the canonical multiset owner: for `g ∈ D[X]` with `g ≠ 0` and any
multiset `s : Multiset D`, the product `∏_{x ∈ s} (X - x)` divides `g` if and only if `s` is
dominated by the multiset of roots of `g`,

`(s.map fun x ↦ X - C x).prod ∣ g ↔ s ≤ g.roots`.

This is mathlib's `Multiset.prod_X_sub_C_dvd_iff_le_roots` with its `g ≠ 0` side condition, the
normal form through which multiplicity and root-count facts (e.g.
`Polynomial.card_le_degree_of_subset_roots`) are stated. -/
theorem theorem_7_4_5_multiset {D : Type u} [CommRing D] [IsDomain D]
    (g : Polynomial D) (hg : g ≠ 0) (s : Multiset D) :
    (s.map fun x ↦ Polynomial.X - Polynomial.C x).prod ∣ g ↔ s ≤ g.roots :=
  Multiset.prod_X_sub_C_dvd_iff_le_roots hg s

end Ch7

end

/- Main labeled entry for this item: Shoup Theorem 7.13 (§7.2.3 Polynomial evaluation), recorded
under the item label `Theorem 7.4.5`. For an integral domain `D` and a finite set `s` of distinct
elements of `D`, the elements of `s` are roots of `g ∈ D[X]` iff `∏_{x ∈ s} (X - x)` divides `g`.

The source-facing `Finset` statement is `Ch7.theorem_7_4_5_roots_iff_prod_dvd`, with its two
directions `Ch7.theorem_7_4_5_prod_dvd_of_roots` and `Ch7.theorem_7_4_5_roots_of_prod_dvd`; the
canonical `Multiset` owner with its `g ≠ 0` side condition is reached through
`Ch7.theorem_7_4_5_multiset`. The shipped mathlib owners reused above are
`Multiset.prod_X_sub_C_dvd_iff_le_roots`, `Polynomial.roots_prod_X_sub_C`,
`Polynomial.prod_multiset_X_sub_C_dvd`, `Polynomial.dvd_iff_isRoot`, `Polynomial.IsRoot`, and
`Polynomial.roots`, checked below. -/
#check @Multiset.prod_X_sub_C_dvd_iff_le_roots
#check @Polynomial.roots_prod_X_sub_C
#check @Polynomial.prod_multiset_X_sub_C_dvd
#check @Polynomial.dvd_iff_isRoot
#check @Polynomial.IsRoot
#check @Polynomial.roots
#check @Ch7.theorem_7_4_5_roots_iff_prod_dvd
#check @Ch7.theorem_7_4_5_prod_dvd_of_roots
#check @Ch7.theorem_7_4_5_roots_of_prod_dvd
#check @Ch7.theorem_7_4_5_multiset
