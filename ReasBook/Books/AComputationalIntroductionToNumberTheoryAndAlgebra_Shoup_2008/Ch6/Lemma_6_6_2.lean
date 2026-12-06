/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.FiniteAbelian.InvariantFactor

/-!
# Lemma 6.6.2: uniqueness of invariant factors

Shoup, Lemma 6.47, §6.6 "The structure of finite abelian groups" (carried under this item's
label `Lemma 6.6.2`). If `G := Z_{m_1} × ⋯ × Z_{m_t}` and `H := Z_{n_1} × ⋯ × Z_{n_t}` are
isomorphic, where the `m_i` and `n_i` are positive integers (possibly `1`) forming divisibility
chains (`m_i ∣ m_{i+1}`, `n_i ∣ n_{i+1}`), then `m_i = n_i` for every `i`. This is the uniqueness
half of the invariant-factor form of the structure theorem for finite abelian groups.

Translation. `Z_m` is the additive cyclic group `ZMod m`; the finite product
`Z_{m_1} × ⋯ × Z_{m_t}` is `∀ i : Fin t, ZMod (m i)`; the isomorphism hypothesis is read through
the chapter's dictionary (Exercise 6.4.1) as `Nonempty (· ≃+ ·)`; and the conclusion
`m_i = n_i for all i` is the function equality `m = n`.

The divisibility chain is stated as the adjacency relation `i.val + 1 = j.val → m i ∣ m j` on
`Fin t` rather than the paper notation `i = 1, …, t - 1`, which keeps the index arithmetic inside
`Fin t` and stays meaningful when `t = 0`. Positivity of the `m_i`, `n_i` keeps the source's
"positive integers" domain honest, since `ZMod 0` is infinite.

The reusable mathematics is owned by `ReasLib.Algebra.FiniteAbelian.InvariantFactor` as
`FiniteAbelian.invariantFactors_eq_of_isomorphicProducts` (the function equality `m = n`) and its
coordinate companion `FiniteAbelian.invariantFactors_eq_of_isomorphicProducts_apply`
(`m i = n i` for `i : Fin t`); the labeled `#check` block below records the source-facing entry.
-/

public section

namespace Ch6

/- Lemma 6.6.2: if the finite abelian groups `∀ i : Fin t, ZMod (m i)` and `∀ i : Fin t, ZMod (n i)`
are isomorphic, the sequences `m` and `n` consist of positive integers, and each is a divisibility
chain, then `m = n`; equivalently `m i = n i` for every index `i : Fin t`. Both forms are owned by
the reusable module `ReasLib.Algebra.FiniteAbelian.InvariantFactor`. -/
#check @FiniteAbelian.invariantFactors_eq_of_isomorphicProducts
#check @FiniteAbelian.invariantFactors_eq_of_isomorphicProducts_apply

end Ch6

end
