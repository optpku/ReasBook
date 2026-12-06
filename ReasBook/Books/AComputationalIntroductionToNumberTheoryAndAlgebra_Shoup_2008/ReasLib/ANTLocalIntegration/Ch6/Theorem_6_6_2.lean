/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_6_2_InvariantFactors
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Lemma_6_6_1
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Theorem 6.6.2 (Shoup, Theorem 6.45): invariant factors of a finite abelian group

A finite abelian group with more than one element is isomorphic to a direct product of additive
cyclic groups `Z_{m_1} × ⋯ × Z_{m_t}` with each `m_i > 1` and `m_i ∣ m_{i+1}` for
`i = 1, …, t - 1`; moreover the sequence `(m_1, …, m_t)` is uniquely determined by the group and
its last entry `m_t` is the exponent of the group.

Translation. `G : Type u` is the finite abelian group (an `AddCommGroup` with `Finite G` and,
for the existence and combined clauses, `Nontrivial G`). `Z_m` is the additive group
`ZMod m`; the product `Z_{m_1} × ⋯ × Z_{m_t}` is the dependent product
`∀ i : Fin (t + 1), ZMod (m i)` over the one-based length `t + 1` with `t ≥ 0`; an isomorphism is
an additive equivalence `≃+`, recorded as `Nonempty (· ≃+ ·)`; `m_i > 1` is `1 < m i`;
`m_i ∣ m_{i+1}` is `Ch6.InvariantFactorChain m`; `m_t` is `m (Fin.last t)`; and "the exponent"
is mathlib's `AddMonoid.exponent` (chapter owner `Ch6.exponentAsNat`).

Lemma 6.46 supplies existence by successively splitting off a cyclic factor of maximal order.
For uniqueness, prime-torsion counts determine the length, and the existing uniqueness result
handles equal lengths.
-/

public section

universe u

namespace Ch6

/-- **Theorem 6.6.2** (Shoup, Theorem 6.45, existence): a finite abelian group with more than one
element is isomorphic to a direct product of additive cyclic groups `ZMod (m i)`, `i : Fin t`,
where each factor is greater than `1`, the sizes form a divisibility chain
`m_i ∣ m_{i+1}`, and the last factor is the exponent of the group. -/
theorem finiteAbelian_invariantFactors_with_exponent {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (t : ℕ) (m : Fin (t + 1) → ℕ), (∀ i, 1 < m i) ∧ InvariantFactorChain m ∧
      Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) ∧
      AddMonoid.exponent G = m (Fin.last t) := by
  letI : Nontrivial G := hnt
  have hcard : 1 < Nat.card G := by
    by_contra! h
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hn : Nat.card G = 1 := by omega
    exact not_subsingleton G (Nat.card_eq_one_iff_unique.mp hn).1
  obtain ⟨t, ht, m, hone, hchain, he, hlast⟩ :=
    ANT.Ch6.finite_abelian_invariant_factors_existence G hcard
  cases t with
  | zero => omega
  | succ t =>
    exact ⟨t, m, hone, (invariantFactorChain_iff (m := m)).mpr hchain, he,
      (hlast (Fin.last t) rfl).symm⟩

/-- **Theorem 6.6.2** (Shoup, Theorem 6.45, uniqueness): if `G` is isomorphic to two direct
products `∀ i : Fin t, ZMod (m i)` and `∀ i : Fin t, ZMod (n i)` of additive cyclic groups whose
sizes are greater than `1` and form divisibility chains, then the factor sequences agree,
`m = n`. -/
theorem finiteAbelian_invariantFactors_with_exponent_unique {G : Type u} [AddCommGroup G]
    {t : ℕ} {m n : Fin (t + 1) → ℕ} (hmone : ∀ i, 1 < m i) (hnone : ∀ i, 1 < n i)
    (hm : InvariantFactorChain m) (hn : InvariantFactorChain n)
    (he : Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))))
    (he' : Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (n i)))) : m = n := by
  obtain ⟨fm⟩ := he
  obtain ⟨fn⟩ := he'
  exact FiniteAbelian.invariantFactors_eq_of_isomorphicProducts m n
    (fun i ↦ Nat.zero_lt_of_lt (hmone i)) (fun i ↦ Nat.zero_lt_of_lt (hnone i))
    ((invariantFactorChain_iff (m := m)).mp hm) ((invariantFactorChain_iff (m := n)).mp hn)
    ⟨fm.symm.trans fn⟩

/-- **Theorem 6.6.2** (Shoup, Theorem 6.45, combined): a finite abelian group with more than one
element has a direct-product decomposition `∀ i : Fin t, ZMod (m i)` with `m_i > 1`, a
divisibility chain, and last factor equal to the exponent, and any other such decomposition of
the same length has the same factor sequence. -/
theorem finiteAbelian_invariantFactors {G : Type u} [AddCommGroup G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (t : ℕ) (m : Fin (t + 1) → ℕ), (∀ i, 1 < m i) ∧ InvariantFactorChain m ∧
      Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))) ∧
      AddMonoid.exponent G = m (Fin.last t) ∧
      ∀ (n : Fin (t + 1) → ℕ), (∀ i, 1 < n i) → InvariantFactorChain n →
        Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (n i))) → n = m := by
  obtain ⟨t, m, hone, hchain, he, heq⟩ := finiteAbelian_invariantFactors_with_exponent hnt
  exact ⟨t, m, hone, hchain, he, heq,
    fun n hnone hn he' ↦ finiteAbelian_invariantFactors_with_exponent_unique hnone hone hn hchain he' he⟩

/-- Coordinate form of the uniqueness half of **Theorem 6.6.2**: two invariant-factor
decompositions of `G` agree at every index. -/
theorem finiteAbelian_invariantFactors_with_exponent_unique_apply {G : Type u} [AddCommGroup G]
    {t : ℕ} {m n : Fin (t + 1) → ℕ} (hmone : ∀ i, 1 < m i) (hnone : ∀ i, 1 < n i)
    (hm : InvariantFactorChain m) (hn : InvariantFactorChain n)
    (he : Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (m i))))
    (he' : Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (n i)))) (i : Fin (t + 1)) :
    m i = n i := by
  exact congrFun
    (finiteAbelian_invariantFactors_with_exponent_unique hmone hnone hm hn he he') i

private theorem torsion_card_pi_zmod {u : ℕ} (f : Fin u → ℕ)
    (hf : ∀ i, 0 < f i) (k : ℕ) :
    Nat.card {a : ∀ i, ZMod (f i) // k • a = 0} = ∏ i, (f i).gcd k := by
  let Q (i : Fin u) := (nsmulAddMonoidHom k : ZMod (f i) →+ ZMod (f i)).ker
  let e : {a : ∀ i, ZMod (f i) // k • a = 0} ≃ ∀ i, Q i :=
    { toFun := fun a i ↦ ⟨a.val i, congrFun a.property i⟩
      invFun := fun a ↦ ⟨fun i ↦ (a i).val, funext fun i ↦ (a i).property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  letI : NeZero (f i) := ⟨(hf i).ne'⟩
  simpa only [Nat.card_zmod] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (f i)) k

private theorem torsion_counts_eq_of_addEquiv {u v : ℕ} {f : Fin u → ℕ} {g : Fin v → ℕ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (e : (∀ i, ZMod (f i)) ≃+ (∀ i, ZMod (g i))) (k : ℕ) :
    (∏ i, (f i).gcd k) = ∏ i, (g i).gcd k := by
  let et : {a : ∀ i, ZMod (f i) // k • a = 0} ≃ {a : ∀ i, ZMod (g i) // k • a = 0} :=
    { toFun := fun a ↦ ⟨e a.val, by rw [← map_nsmul, a.property, map_zero]⟩
      invFun := fun a ↦ ⟨e.symm a.val, by rw [← map_nsmul, a.property, map_zero]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun a ↦ Subtype.ext (e.apply_symm_apply a.val) }
  rw [← torsion_card_pi_zmod f hf, ← torsion_card_pi_zmod g hg]
  exact Nat.card_congr et

private theorem length_le_of_torsion_counts_le {u v : ℕ} (f : Fin (u + 1) → ℕ)
    (g : Fin (v + 1) → ℕ) (hf : ∀ i, 1 < f i) (hchain : InvariantFactorChain f)
    (hcounts : ∀ k : ℕ, (∏ i, (f i).gcd k) ≤ ∏ i, (g i).gcd k) :
    u + 1 ≤ v + 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hf 0))
  have hd0 (i : Fin (u + 1)) : f 0 ∣ f i := by
    refine Fin.induction (dvd_refl _) ?_ i
    intro j hj
    exact hj.trans ((invariantFactorChain_iff (m := f)).mp hchain j.castSucc j.succ rfl)
  have hgcd (i : Fin (u + 1)) : (f i).gcd p = p :=
    Nat.gcd_eq_right_iff_dvd.mpr (hd.trans (hd0 i))
  have hleft : (∏ i, (f i).gcd p) = p ^ (u + 1) := by simp [hgcd]
  have hright : (∏ i, (g i).gcd p) ≤ p ^ (v + 1) := by
    calc
      _ ≤ ∏ _i : Fin (v + 1), p := Finset.prod_le_prod' (fun i _ ↦ Nat.gcd_le_right (g i) hp.pos)
      _ = _ := by simp
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp (hleft ▸ (hcounts p).trans hright)

/-- Uniqueness includes the number of factors as well as their ordered values. -/
theorem finiteAbelian_invariantFactors_unique_list {G : Type u} [AddCommGroup G]
    {s t : ℕ} {m : Fin (s + 1) → ℕ} {n : Fin (t + 1) → ℕ}
    (hmone : ∀ i, 1 < m i) (hnone : ∀ i, 1 < n i)
    (hm : InvariantFactorChain m) (hn : InvariantFactorChain n)
    (he : Nonempty (G ≃+ ((i : Fin (s + 1)) → ZMod (m i))))
    (he' : Nonempty (G ≃+ ((i : Fin (t + 1)) → ZMod (n i)))) :
    List.ofFn m = List.ofFn n := by
  obtain ⟨fm⟩ := he
  obtain ⟨fn⟩ := he'
  have hcounts (p : ℕ) : (∏ i, (m i).gcd p) = ∏ i, (n i).gcd p :=
    torsion_counts_eq_of_addEquiv
      (fun i ↦ Nat.zero_lt_of_lt (hmone i)) (fun i ↦ Nat.zero_lt_of_lt (hnone i))
      (fm.symm.trans fn) p
  have hst := length_le_of_torsion_counts_le m n hmone hm (fun p ↦ (hcounts p).le)
  have hts := length_le_of_torsion_counts_le n m hnone hn (fun p ↦ (hcounts p).ge)
  have hlen : s = t := by omega
  subst t
  exact congrArg List.ofFn
    (finiteAbelian_invariantFactors_with_exponent_unique hmone hnone hm hn ⟨fm⟩ ⟨fn⟩)

end Ch6

end
