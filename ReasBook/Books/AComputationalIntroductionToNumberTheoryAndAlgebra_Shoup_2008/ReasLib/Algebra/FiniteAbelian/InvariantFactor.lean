/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Uniqueness of invariant factors of a finite abelian group

The invariant-factor form of the structure theorem for finite abelian groups writes a finite
abelian group as a product of additive cyclic groups `ZMod (m i)`, `i : Fin t`, whose sizes form a
divisibility chain. This module records the uniqueness half of that statement: the chain of cyclic
factors is determined up to the group isomorphism, so two isomorphic products of cyclic groups with
divisibility chains have the same factor sequence.

The cyclic factor `Z_m` of the source is the additive group `ZMod m`, and the finite product
`Z_{m_1} × ⋯ × Z_{m_t}` is the dependent product `∀ i : Fin t, ZMod (m i)`, whose group law is
componentwise addition. Positivity of the individual factors is required because `ZMod 0` is the
infinite group `ℤ`; the divisibility chain is expressed as the successor-adjacency relation
`i.val + 1 = j.val → m i ∣ m j` on `Fin t`, which keeps the index arithmetic inside `Fin t`.
-/

@[expose] public section

namespace FiniteAbelian

/-- Uniqueness of invariant factors: if the products `∀ i : Fin t, ZMod (m i)` and
`∀ i : Fin t, ZMod (n i)` of additive cyclic groups are isomorphic, the factors `m` and `n` are
positive, and each is a divisibility chain (`m i ∣ m j` resp. `n i ∣ n j` whenever `j` is the
successor of `i`), then the factor sequences agree, `m = n`.

The isomorphism hypothesis is stated as `Nonempty (· ≃+ ·)`, i.e. an additive isomorphism
exists. -/
theorem invariantFactors_eq_of_isomorphicProducts {t : ℕ} (m n : Fin t → ℕ)
    (hmpos : ∀ i, 0 < m i) (hnpos : ∀ i, 0 < n i)
    (hm : ∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j)
    (hn : ∀ i j : Fin t, i.1 + 1 = j.1 → n i ∣ n j)
    (h : Nonempty ((∀ i : Fin t, ZMod (m i)) ≃+ (∀ i : Fin t, ZMod (n i)))) : m = n :=
  by
    classical
    let K {u : ℕ} (f : Fin u → ℕ) (k : ℕ) := {a : ∀ i, ZMod (f i) // k • a = 0}
    have cardK {u : ℕ} (f : Fin u → ℕ) (hf : ∀ i, 0 < f i) (k : ℕ) :
        Nat.card (K f k) = ∏ i, (f i).gcd k := by
      let Q (i : Fin u) := (nsmulAddMonoidHom k : ZMod (f i) →+ ZMod (f i)).ker
      let e : K f k ≃ ∀ i, Q i :=
        { toFun := fun a i => ⟨a.1 i, congrFun a.2 i⟩
          invFun := fun a => ⟨fun i => (a i).1, funext fun i => (a i).2⟩
          left_inv := fun a => Subtype.ext rfl
          right_inv := fun a => funext fun i => Subtype.ext rfl }
      rw [Nat.card_congr e, Nat.card_pi]
      apply Finset.prod_congr rfl
      intro i hi
      letI : NeZero (f i) := ⟨(hf i).ne'⟩
      have hc := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (f i)) k
      rwa [Nat.card_zmod] at hc
    have counts (k : ℕ) : ∏ i, (m i).gcd k = ∏ i, (n i).gcd k := by
      obtain ⟨e⟩ := h
      let e' : K m k ≃ K n k :=
        { toFun := fun a => ⟨e a.1, by rw [← map_nsmul, a.2, map_zero]⟩
          invFun := fun a => ⟨e.symm a.1, by rw [← map_nsmul, a.2, map_zero]⟩
          left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
          right_inv := fun a => Subtype.ext (e.apply_symm_apply a.1) }
      rw [← cardK m hmpos, ← cardK n hnpos]
      exact Nat.card_congr e'
    have factors {u : ℕ} (f : Fin u → ℕ) (hf : ∀ i, 0 < f i) (k : ℕ)
        (he : ∏ i, (f i).gcd k = ∏ i, f i) (i : Fin u) : f i ∣ k := by
      by_contra hi
      have hle (j : Fin u) : (f j).gcd k ≤ f j :=
        Nat.le_of_dvd (hf j) (Nat.gcd_dvd_left _ _)
      have hlt : (f i).gcd k < f i := by
        apply lt_of_le_of_ne (hle i)
        intro he'
        exact hi (he' ▸ Nat.gcd_dvd_right (f i) k)
      have hp : ∏ j, (f j).gcd k < ∏ j, f j :=
        Finset.prod_lt_prod (fun j _ => Nat.gcd_pos_of_pos_left k (hf j))
          (fun j _ => hle j) ⟨i,Finset.mem_univ _,hlt⟩
      omega
    have chain {u : ℕ} (f : Fin (u + 1) → ℕ)
        (hf : ∀ i j : Fin (u + 1), i.1 + 1 = j.1 → f i ∣ f j)
        (i : Fin (u + 1)) : f i ∣ f (Fin.last u) := by
      refine Fin.reverseInduction (dvd_refl _) ?_ i
      intro j hj
      exact (hf j.castSucc j.succ rfl).trans hj
    clear h cardK K
    induction t with
    | zero =>
        funext i
        exact Fin.elim0 i
    | succ t ih =>
        have pEq : ∏ i, m i = ∏ i, n i := by
          simpa only [Nat.gcd_zero_right] using counts 0
        have hmp : ∏ i, (m i).gcd (m (Fin.last t)) = ∏ i, m i := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Nat.gcd_eq_left_iff_dvd.mpr (chain m hm i)
        have hnp : ∏ i, (n i).gcd (n (Fin.last t)) = ∏ i, n i := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Nat.gcd_eq_left_iff_dvd.mpr (chain n hn i)
        have hmLast : m (Fin.last t) ∣ n (Fin.last t) := by
          apply factors m hmpos _ _ _
          rw [counts, hnp, pEq]
        have hnLast : n (Fin.last t) ∣ m (Fin.last t) := by
          apply factors n hnpos _ _ _
          rw [← counts, hmp, pEq]
        have hlast := Nat.dvd_antisymm hmLast hnLast
        have hcounts' (k : ℕ) :
            ∏ i : Fin t, (m i.castSucc).gcd k = ∏ i : Fin t, (n i.castSucc).gcd k := by
          have hh := counts k
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hlast] at hh
          exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left k (hnpos (Fin.last t))) hh
        have hpref := ih (fun i : Fin t => m i.castSucc) (fun i : Fin t => n i.castSucc)
          (fun i => hmpos i.castSucc) (fun i => hnpos i.castSucc)
          (fun i j hij => hm i.castSucc j.castSucc hij)
          (fun i j hij => hn i.castSucc j.castSucc hij) hcounts'
        funext i
        exact Fin.lastCases hlast (fun j => congrFun hpref j) i

/-- Coordinate form of the uniqueness of invariant factors: under the same hypotheses, the factor
sequences agree at each index, `m i = n i`. This is the pointwise reading of
`invariantFactors_eq_of_isomorphicProducts`, giving coordinate equality without unfolding the
function equality. -/
theorem invariantFactors_eq_of_isomorphicProducts_apply {t : ℕ} (m n : Fin t → ℕ)
    (hmpos : ∀ i, 0 < m i) (hnpos : ∀ i, 0 < n i)
    (hm : ∀ i j : Fin t, i.1 + 1 = j.1 → m i ∣ m j)
    (hn : ∀ i j : Fin t, i.1 + 1 = j.1 → n i ∣ n j)
    (h : Nonempty ((∀ i : Fin t, ZMod (m i)) ≃+ (∀ i : Fin t, ZMod (n i)))) (i : Fin t) :
    m i = n i :=
  by exact congrFun (invariantFactors_eq_of_isomorphicProducts m n hmpos hnpos hm hn h) i

end FiniteAbelian

end
