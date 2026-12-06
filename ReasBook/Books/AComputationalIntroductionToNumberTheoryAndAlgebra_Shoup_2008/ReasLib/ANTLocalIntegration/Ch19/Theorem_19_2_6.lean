/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_6_MonicProducts

/-!
# Theorem 19.2.6: `X ^ (q ^ l) - X` is the product of `P k` over `k ∣ l`

Over a finite field `F` with `q` elements, the polynomial `X ^ (q ^ l) - X` factors as the
product, over all positive divisors `k` of the positive integer `l`, of the product `P k` of
all monic irreducible polynomials in `F[X]` of degree `k`. Here `q` is `Fintype.card F` and
`Ch19.monicIrreducibleProduct F k` is the source's `P k`.
-/

@[expose] public section

universe u

open Polynomial

namespace Ch19

/-- Theorem 19.2.6. Let `P k` be the product of all monic irreducible polynomials in `F[X]` of
degree `k`. For every positive integer `l`,
`X ^ (q ^ l) - X = ∏ k ∈ l.divisors, P k`, where `q = Fintype.card F` and the product is over
all positive divisors `k` of `l`. -/
theorem X_pow_card_pow_sub_X_eq_prod_monicIrreducible (F : Type u) [Field F] [Fintype F]
    (l : ℕ) (hl : 0 < l) :
    (X ^ (Fintype.card F ^ l) - X : F[X]) =
      ∏ k ∈ l.divisors, monicIrreducibleProduct F k :=
  by
    classical
    let q := Fintype.card F
    let f : F[X] := X ^ (q ^ l) - X
    have hq : 1 < q := Fintype.one_lt_card
    have hql : 1 < q ^ l := by
      simpa only [pow_zero] using (Nat.pow_lt_pow_iff_right hq).2 hl
    have hmonic : f.Monic := monic_X_pow_sub (by
      rw [degree_X]
      exact_mod_cast hql)
    have hsep : f.Separable := by
      rw [separable_def]
      have hcast : ((q ^ l : ℕ) : F) = 0 := by
        rw [Nat.cast_pow]
        change (Fintype.card F : F) ^ l = 0
        rw [FiniteField.cast_card_eq_zero, zero_pow hl.ne']
      change IsCoprime f (derivative (X ^ (q ^ l) - X))
      rw [derivative_sub, derivative_X_pow, derivative_X, hcast, C_0, zero_mul, zero_sub]
      exact isCoprime_one_right.neg_right
    have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonic.ne_zero).mp hsep.squarefree
    have hdvd (g : F[X]) (hg : Irreducible g) : g ∣ f ↔ g.natDegree ∣ l := by
      constructor
      · intro h
        exact hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by simpa [f, q, Nat.card_eq_fintype_card] using h)
      · rintro ⟨m, hm⟩
        letI : Fact (Irreducible g) := ⟨hg⟩
        haveI : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
        haveI : Finite (AdjoinRoot g) := Module.finite_of_finite F
        letI := Fintype.ofFinite (AdjoinRoot g)
        have hcard : Fintype.card (AdjoinRoot g) = q ^ g.natDegree := by
          rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hg.ne_zero).finrank,
            AdjoinRoot.powerBasis_dim]
        apply AdjoinRoot.mk_eq_zero.mp
        rw [← AdjoinRoot.aeval_eq]
        simp only [f, map_sub, map_pow, aeval_X, sub_eq_zero]
        rw [hm, pow_mul, ← hcard]
        exact FiniteField.pow_card_pow m _
    let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    let T (k : ℕ) : Finset F[X] :=
      Finset.univ.image (fun g : {g : MonicDegreeEq F k // Irreducible g.1} ↦ g.1.1)
    have hT (k : ℕ) (g : F[X]) :
        g ∈ T k ↔ Irreducible g ∧ g.Monic ∧ g.natDegree = k := by
      constructor
      · intro hg
        rcases Finset.mem_image.mp hg with ⟨⟨p, hirr⟩, _, rfl⟩
        exact ⟨hirr, p.monic, p.natDegree⟩
      · rintro ⟨hirr, hmon, hdeg⟩
        exact Finset.mem_image.mpr ⟨⟨MonicDegreeEq.mk g hmon hdeg, hirr⟩, Finset.mem_univ _, rfl⟩
    have hprod (k : ℕ) : ∏ x ∈ T k, x = monicIrreducibleProduct F k := by
      change ∏ x ∈ Finset.univ.image
        (fun g : {g : MonicDegreeEq F k // Irreducible g.1} ↦ g.1.1), x = _
      rw [Finset.prod_image]
      · rfl
      · intro a _ b _ h
        exact Subtype.ext (Subtype.ext h)
    have hd : Set.PairwiseDisjoint (↑l.divisors : Set ℕ) T := by
      intro k _ k' _ hne
      apply Finset.disjoint_left.mpr
      intro g hg hg'
      exact hne (((hT k g).1 hg).2.2.symm.trans ((hT k' g).1 hg').2.2)
    have hsets : S = l.divisors.biUnion T := by
      ext g
      constructor
      · intro hg
        have h := (Polynomial.mem_normalizedFactors_iff hmonic.ne_zero).1 (Multiset.mem_toFinset.mp hg)
        refine Finset.mem_biUnion.mpr ⟨g.natDegree, Nat.mem_divisors.mpr ⟨(hdvd g h.1).1 h.2.2, hl.ne'⟩, ?_⟩
        exact (hT _ _).2 ⟨h.1, h.2.1, rfl⟩
      · intro hg
        obtain ⟨k, hk, hkg⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨hirr, hm, hdeg⟩ := (hT k g).1 hkg
        have hl' : g.natDegree ∣ l := hdeg.symm ▸ (Nat.mem_divisors.mp hk).1
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hmonic.ne_zero).2
          ⟨hirr, hm, (hdvd g hirr).2 hl'⟩)
    have hs : (∏ g ∈ S, g) = f := by
      have h := leadingCoeff_mul_prod_normalizedFactors f
      rw [hmonic.leadingCoeff, C_1, one_mul] at h
      change S.prod id = f
      rw [← Finset.prod_val]
      change ((UniqueFactorizationMonoid.normalizedFactors f).toFinset.val).prod = f
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      exact h
    change f = _
    rw [← hs, hsets, Finset.prod_biUnion hd]
    exact Finset.prod_congr rfl (fun k _ ↦ hprod k)

end Ch19

end
