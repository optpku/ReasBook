/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.FiniteAbelian.InvariantFactor
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.Exponent

/-!
# Invariant factors of a finite abelian group

Reusable vocabulary for the invariant-factor form of the structure theorem for finite abelian
groups (Shoup, Theorem 6.45): a finite abelian group with more than one element is isomorphic
to the dependent product `∀ i : Fin t, ZMod (m i)` of additive cyclic groups with `1 < m i` and a
divisibility chain `m i ∣ m j` for successors `j` of `i`, and the last factor `m (Fin.last t)`
is the exponent of the group.

`Z_m` is the additive group `ZMod m`. The divisibility chain is the successor-adjacency relation
`i.val + 1 = j.val → m i ∣ m j` on `Fin t`, matching
`FiniteAbelian.invariantFactors_eq_of_isomorphicProducts`, the project's uniqueness owner for
invariant factors. The exponent is mathlib's canonical `AddMonoid.exponent` (chapter owner
`Ch6.exponentAsNat`).
-/

public section

universe u

namespace Ch6

/-- An `InvariantFactorChain` for `m : Fin t → ℕ` is the divisibility condition
`m i ∣ m j` whenever `j` is the successor of `i`, the source's `m_i ∣ m_{i+1}` for
`i = 1, …, t - 1`. -/
def InvariantFactorChain {t : ℕ} (m : Fin t → ℕ) : Prop :=
  ∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j

/-- `InvariantFactorChain` unfolds to the successor-adjacency divisibility condition. -/
theorem invariantFactorChain_iff {t : ℕ} (m : Fin t → ℕ) :
    InvariantFactorChain m ↔ ∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j := by
  unfold InvariantFactorChain
  rfl

/-- In an invariant-factor chain, every factor divides the last one; this is what makes the
last factor the exponent of the product. -/
theorem dvd_last_of_invariantFactorChain {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hm : InvariantFactorChain m) (i : Fin (t + 1)) : m i ∣ m (Fin.last t) := sorry

/-- The additive order of the generator `1 : ZMod n` is `n`, the cyclic factor size. -/
theorem addOrderOf_one_zmod (n : ℕ) : addOrderOf (1 : ZMod n) = n :=
  ZMod.addOrderOf_one n

/-- The exponent of the product `∀ i : Fin t, ZMod (m i)` is the least common multiple of the
factor sizes, via the exponent of a product and the additive order of `1 : ZMod n`. -/
theorem exponent_pi_zmod (m : Fin t → ℕ) :
    AddMonoid.exponent ((i : Fin t) → ZMod (m i)) = Finset.univ.lcm (fun i ↦ m i) := sorry

/-- Along a divisibility chain of factors greater than `1`, the lcm of the factors is the last
factor, so the exponent of the product `∀ i : Fin t, ZMod (m i)` is `m (Fin.last t)`. -/
theorem exponent_pi_zmod_of_chain {t : ℕ} {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m) :
    AddMonoid.exponent ((i : Fin (t + 1)) → ZMod (m i)) = m (Fin.last t) := sorry

/-- The exponent of a finite additive group is invariant under additive isomorphism. -/
theorem exponent_eq_of_addEquiv {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : AddMonoid.exponent G = AddMonoid.exponent H := sorry

/-- A group isomorphic to a product of cyclic factors with divisibility chain and factors
greater than `1` has exponent equal to the last factor: the exponent clause of Shoup,
Theorem 6.45 transported along the isomorphism. -/
theorem exponent_eq_last_of_iso_pi_zmod {G : Type u} [AddCommGroup G] {t : ℕ}
    {m : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m)
    (e : G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) :
    AddMonoid.exponent G = m (Fin.last t) := sorry

/-- The chapter's numeric exponent owner `exponentAsNat` agrees with the last factor of an
invariant-factor presentation. -/
theorem exponentAsNat_eq_last_of_iso_pi_zmod {G : Type u} [AddCommGroup G] {t : ℕ}
    {m : Fin (t + 1) → ℕ} (hmone : ∀ i, 1 < m i) (hm : InvariantFactorChain m)
    (e : G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) :
    exponentAsNat G = m (Fin.last t) := sorry

/-- For a positive factor family, the corresponding cyclic product is nontrivial: in particular a
product of cyclic groups with more than one factor greater than `1` satisfies the source's
"more than one element" hypothesis. -/
theorem nontrivial_pi_zmod_of_exists_one_lt {t : ℕ} {m : Fin t → ℕ}
    (i : Fin t) (hi : 1 < m i) : Nontrivial ((j : Fin t) → ZMod (m j)) := sorry

end Ch6

end
