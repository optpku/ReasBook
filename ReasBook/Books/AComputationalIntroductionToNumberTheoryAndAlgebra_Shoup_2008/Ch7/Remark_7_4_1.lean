/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Remark 7.4.1: evaluation in an extension ring, and roots of a polynomial

Shoup, §7.2.3 "Polynomial evaluation" (the paragraph following Example 7.29): suppose `R` is a
subring of a ring `E`. Then every polynomial `g = Σ_{i=0}^{k} aᵢ Xⁱ ∈ R[X]` defines a polynomial
function from `E` to `E` that sends `α ∈ E` to `Σ_{i=0}^{k} aᵢ αⁱ ∈ E`, and the value of this
function is denoted `g(α)`. We say that `α` is a root of `g` if `g(α) = 0`.

The subring `R ⊆ E` is encoded by the ring hom `Subring.subtype R : R →+* E`, exactly as in the
sibling `Ch7.Theorem_7_4_3`, so that `g(α)` is the canonical
`Polynomial.eval₂ (Subring.subtype R) α`. The power-sum law `g(α) = Σᵢ aᵢ αⁱ` is the shipped
mathlib fact `Polynomial.eval₂_eq_sum_range`, and the "polynomial function" viewpoint is the
bundled owner `Polynomial.eval₂RingHom`. The one genuinely new source notion is the root predicate
`α is a root of g`, owned here by `Ch7.IsRootOf`; mathlib's `Polynomial.IsRoot` is same-ring only
and appears only as the `R = E` specialization bridge.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- Remark 7.4.1. Let `R` be a subring of a ring `E`. For `α ∈ E` and `g ∈ R[X]`, we say that `α`
is a root of `g` if `g(α) = 0`, where `g(α)` is the value of the polynomial function `E → E` given
by `Polynomial.eval₂ (Subring.subtype R) α`. This predicate is the cross-ring root notion of the
source; mathlib's same-ring `Polynomial.IsRoot` is recovered as the `R = E` specialization. -/
noncomputable def IsRootOf {E : Type u} [Ring E] (R : Subring E) (α : E)
    (g : Polynomial R) : Prop :=
  g.eval₂ (Subring.subtype R) α = 0

/-- Remark 7.4.1. Let `R` be a subring of a ring `E`. The polynomial `g = Σ_{i=0}^{k} aᵢ Xⁱ ∈ R[X]`
defines the polynomial function `E → E` sending `α ∈ E` to `Σ_{i=0}^{k} aᵢ αⁱ ∈ E`: the finite
power-sum form of `g(α)`, realized by `Polynomial.eval₂_eq_sum_range`. -/
theorem remark_7_4_1_eval₂_eq_sum {E : Type u} [Ring E] (R : Subring E) (g : Polynomial R)
    (α : E) :
    g.eval₂ (Subring.subtype R) α =
      ∑ i ∈ Finset.range (g.natDegree + 1), Subring.subtype R (g.coeff i) * α ^ i :=
  sorry

/-- Remark 7.4.1. Defining characterization of the root predicate: `α ∈ E` is a root of
`g ∈ R[X]` if and only if `g(α) = 0`, with `g(α) = Polynomial.eval₂ (Subring.subtype R) α`. -/
theorem remark_7_4_1_isRootOf_iff {E : Type u} [Ring E] (R : Subring E) (α : E)
    (g : Polynomial R) :
    IsRootOf R α g ↔ g.eval₂ (Subring.subtype R) α = 0 :=
  sorry

/-- Remark 7.4.1. Same-ring specialization: over the top subring `⊤ : Subring E`, the cross-ring
root predicate `Ch7.IsRootOf` agrees with mathlib's canonical `Polynomial.IsRoot` after viewing
`g ∈ E[X]` as a polynomial over the top subring via the ring isomorphism
`Subring.topEquiv : ↥(⊤ : Subring E) ≃+* E`, so the source's
root notion restricts to the base-ring meaning when `R = E`. -/
theorem remark_7_4_1_isRootOf_iff_isRoot {E : Type u} [Ring E] (α : E) (g : Polynomial E) :
    IsRootOf (⊤ : Subring E) α (g.map (Subring.topEquiv).symm.toRingHom) ↔
      g.IsRoot α :=
  sorry

end Ch7

end

/- Main labeled entry for this item: Shoup §7.2.3 "Polynomial evaluation", the paragraph following
Example 7.29, recorded under the item label `Remark 7.4.1`. For a subring `R ⊆ E`, a polynomial
`g ∈ R[X]` defines the polynomial function `α ↦ g(α) = Σᵢ aᵢ αⁱ` on `E`, and `α` is a root of `g`
when `g(α) = 0`. The source-facing entries above are the root owner `Ch7.IsRootOf` with its
characterization `Ch7.remark_7_4_1_isRootOf_iff`, the power-sum law
`Ch7.remark_7_4_1_eval₂_eq_sum`, and the same-ring bridge
`Ch7.remark_7_4_1_isRootOf_iff_isRoot`, reusing the shipped mathlib owners `Polynomial.eval₂`,
`Polynomial.eval₂_eq_sum`, `Polynomial.eval₂_eq_sum_range`, `Polynomial.eval₂RingHom`, and
`Subring.subtype`, checked below. -/
#check @Polynomial.eval₂
#check @Polynomial.eval₂_eq_sum
#check @Polynomial.eval₂_eq_sum_range
#check @Polynomial.eval₂RingHom
#check @Subring.subtype
#check @Polynomial.IsRoot
#check @Polynomial.IsRoot.def
#check @Ch7.IsRootOf
#check @Ch7.remark_7_4_1_eval₂_eq_sum
#check @Ch7.remark_7_4_1_isRootOf_iff
#check @Ch7.remark_7_4_1_isRootOf_iff_isRoot
