/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.DirectSum.Basic

/-!
# Exercise 6.6.7: invariant factors of a subgroup of a product of cyclic groups

Shoup, Exercise 6.52, §6.6 "The structure of finite abelian groups" (carried under this item's
label `Exercise 6.6.7`). Suppose `G ≅ Z_{m_1} × ⋯ × Z_{m_t}` with `m_i ∣ m_{i+1}` for
`i = 1, …, t - 1`, and that `H` is a subgroup of `G`. Show that `H ≅ Z_{n_1} × ⋯ × Z_{n_t}`,
where `n_i ∣ n_{i+1}` for `i = 1, …, t - 1` and `n_i ∣ m_i` for `i = 1, …, t`.

Translation. `Z_m` is the additive cyclic group `ZMod m`; the finite product `Z_{m_1} × ⋯ ×
Z_{m_t}` is `∀ i : Fin t, ZMod (m i)`; an isomorphism of abelian groups is read through the
chapter's dictionary as `Nonempty (· ≃+ ·)`; a subgroup is `AddSubgroup G`; and `H` is written as
the ambient carrier of the subgroup `H : AddSubgroup G`. The hypothesis `m_i ∣ m_{i+1}` is the
adjacency relation `∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j` on `Fin t`, and the length `t`
of the ambient product is reused verbatim in the conclusion's type `Fin t → ℕ`, matching the
source's "the same `t`". The conclusion is the source's existence claim, so it is an existential
over the invariant factors `n : Fin t → ℕ`.

`Fin t` has no adjacent pair when `t = 0` or `t = 1`, so the chain hypotheses hold vacuously
there. The hypothesis `hmpos : ∀ i : Fin t, 0 < m i` keeps the factors finite in the same way that
the source's `Z_{m_i}` are cyclic groups of order `m_i`; without it `ZMod 0` would be the infinite
group `ℤ`. The hypothesis `G ≅ Z_{m_1} × ⋯ × Z_{m_t}` is the honest product form, matching the
sibling `Ch6/Exercise_6_6_6.lean`; the source records it as a hypothesis rather than a conclusion
because the exercise assumes the presentation of `G` as given.

The source content is a single theorem, kept here as one flat labeled entry `exercise_6_6_7`; its
three conclusion clauses belong to a single decomposition witness and are stated together.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.6.7 (Shoup, Exercise 6.52): if an abelian group `G` is isomorphic to a finite
product `∀ i : Fin t, ZMod (m i)` of cyclic groups whose orders `m i` are positive and form a
divisibility chain `∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j`, then every subgroup
`H : AddSubgroup G` admits invariant factors `n : Fin t → ℕ` of the same length `t`, with
`∀ i j : Fin t, i.1 + 1 = j.1 → n i ∣ n j`, `n i ∣ m i`, and
`H ≃+ (∀ i : Fin t, ZMod (n i))`.

The isomorphism is expressed through the chapter's dictionary as `Nonempty (· ≃+ ·)`, `Z_m` is
`ZMod m`, and `H` is written as the ambient carrier of `H : AddSubgroup G`. The chain
`m i ∣ m j` for adjacent `i j` is vacuous when `t = 0` or `t = 1`, and positivity of
`m i` ensures the source's factors `Z_{m_i}` are the finite cyclic groups of order `m_i`. -/
theorem exercise_6_6_7 {G : Type u} [AddCommGroup G] (t : ℕ) (m : Fin t → ℕ)
    (hmpos : ∀ i : Fin t, 0 < m i) (hmono : ∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j)
    (H : AddSubgroup G) (hG : Nonempty (G ≃+ (∀ i : Fin t, ZMod (m i)))) :
    ∃ n : Fin t → ℕ,
      (∀ i j : Fin t, i.1 + 1 = j.1 → n i ∣ n j) ∧ (∀ i : Fin t, n i ∣ m i) ∧
        Nonempty (H ≃+ (∀ i : Fin t, ZMod (n i))) :=
  sorry

end Ch6

end

-- Canonical mathlib owners relevant to Exercise 6.6.7: the existence half of the structure theorem
-- for finite abelian groups (direct sum of cyclic groups), the direct-sum/product conversion, and
-- the shipped entry.
#check @AddCommGroup.equiv_directSum_zmod_of_finite
#check @AddCommGroup.equiv_directSum_zmod_of_finite'
#check @DirectSum.addEquivProd
#check @Ch6.exercise_6_6_7
