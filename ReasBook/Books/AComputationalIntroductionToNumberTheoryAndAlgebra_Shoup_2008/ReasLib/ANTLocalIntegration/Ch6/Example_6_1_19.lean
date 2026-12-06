/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Pi.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_19_Product

/-!
# Example 6.1.19: the direct product `G₁ × ⋯ × G_k` of abelian groups

Shoup, Example 6.1.19 (source Example 6.18): if `G₁, …, G_k` are abelian groups, their direct
product `H := G₁ × ⋯ × G_k` consists of all `k`-tuples `(a₁, …, a_k)` with `aᵢ ∈ Gᵢ`, and becomes an
abelian group under the componentwise operation `(a₁, …, a_k) + (b₁, …, b_k) = (a₁ + b₁, …, a_k +
b_k)`, with identity `0_H = (0_{G₁}, …, 0_{G_k})` and negation `-(a₁, …, a_k) = (-a₁, …, -a_k)`. The
operation in the `i`-th component is that of `Gᵢ`. As a special case, if `G = G₁ = ⋯ = G_k`, the
`k`-wise direct product of `G` is denoted `G^{×k}`.

Translation dictionary: the direct product `G₁ × ⋯ × G_k` is the dependent product
`(i : Fin k) → G i`, whose elements are exactly the `k`-tuples `(a₁, …, a_k)`; the abelian-group
structure is mathlib's canonical `Pi.addCommGroup` on that type, and the displayed laws are its
`Pi.add_apply` / `Pi.zero_apply` / `Pi.neg_apply`. The equal-family special case `G^{×k}` is the
transparent abbreviation `Ch6.powProduct k G` (from `Ch6.Example_6_1_19_Product`), definitionally
`Fin k → G`.
-/

public section

universe u

namespace Ch6

/-- Example 6.1.19 (1): the source's componentwise operation on the direct product
`H = G₁ × ⋯ × G_k`, i.e. `(a₁, …, a_k) + (b₁, …, b_k) = (a₁ + b₁, …, a_k + b_k)` in each component,
stated at the dependent product `(i : Fin k) → G i` through mathlib's `Pi.add_apply`. -/
theorem directProduct_add_apply {k : ℕ} {G : Fin k → Type u} [∀ i, AddCommGroup (G i)]
    (a b : ∀ i : Fin k, G i) (i : Fin k) :
    (a + b) i = a i + b i :=
  sorry

/-- Example 6.1.19 (2): the identity of the source's direct product is the all-zero tuple
`0_H = (0_{G₁}, …, 0_{G_k})`, stated as the value-level law
`(0 : (i : Fin k) → G i) = fun _ ↦ 0`. -/
theorem directProduct_zero {k : ℕ} {G : Fin k → Type u} [∀ i, AddCommGroup (G i)] :
    (0 : ∀ i : Fin k, G i) = fun _ ↦ 0 :=
  sorry

/-- Example 6.1.19 (3): negation on the source's direct product,
`-(a₁, …, a_k) = (-a₁, …, -a_k)`, stated at the dependent product `(i : Fin k) → G i` through
mathlib's `Pi.neg_apply`. -/
theorem directProduct_neg_apply {k : ℕ} {G : Fin k → Type u} [∀ i, AddCommGroup (G i)]
    (a : ∀ i : Fin k, G i) (i : Fin k) :
    (-a) i = -(a i) :=
  sorry

/-- Example 6.1.19 (4): the special case `G = G₁ = ⋯ = G_k`, where the `k`-wise direct product of
`G` is the direct power `G^{×k}`, carried by the transparent abbreviation `Ch6.powProduct k G`
and inheriting the same componentwise abelian-group structure from `Pi.addCommGroup`. -/
theorem powProduct_isDirectPower (k : ℕ) (G : Type u) [AddCommGroup G] :
    (∀ a b : powProduct k G, ∀ i : Fin k, (a + b) i = a i + b i) ∧
      (∀ a : powProduct k G, ∀ i : Fin k, (-a) i = -(a i)) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Example 6.1.19: the componentwise abelian-group structure on
-- the dependent product (so `AddCommGroup ((i : Fin k) → G i)` is found by inference), its
-- componentwise apply-laws, the direct-power abbreviation, and the shipped source-facing entries.
#check @Pi.addCommGroup
#check @Pi.add_apply
#check @Pi.zero_apply
#check @Pi.neg_apply
#check @Ch6.powProduct
#check @Ch6.powProduct_add_apply
#check @Ch6.powProduct_zero
#check @Ch6.powProduct_neg_apply
#check @Ch6.directProduct_add_apply
#check @Ch6.directProduct_zero
#check @Ch6.directProduct_neg_apply
#check @Ch6.powProduct_isDirectPower
