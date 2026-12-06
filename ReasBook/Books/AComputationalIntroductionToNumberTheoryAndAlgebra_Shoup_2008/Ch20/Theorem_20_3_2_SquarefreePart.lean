/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_3_1
public import Mathlib.RingTheory.Polynomial.Radical
public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

@[expose] public section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- Use the multiplicity in the normalized multiset, then take each selected
monic irreducible only once. -/
noncomputable def sfdPart (p : ℕ) (f : F[X]) : F[X] :=
  ∏ g ∈ (normalizedFactors f).toFinset.filter (fun g ↦ (normalizedFactors f).count g % p ≠ 0), g

theorem mem_factors_sfdPart {p : ℕ} {f q : F[X]} (hf_monic : f.Monic) :
    q ∈ normalizedFactors (sfdPart p f) ↔
      Irreducible q ∧ q.Monic ∧ (normalizedFactors f).count q % p ≠ 0 := by
        let T := (normalizedFactors f).toFinset.filter (fun q ↦ (normalizedFactors f).count q % p ≠ 0)
        have hm (g : F[X]) (hg : g ∈ T.val) : Irreducible g ∧ g.Monic := by
          have hz : g ∈ normalizedFactors f :=
            Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_val.mp hg)).1
          exact ⟨(Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp hz).1,
            (Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp hz).2.1⟩
        have hT : normalizedFactors (sfdPart p f) = T.val := by
          change normalizedFactors (T.prod id) = T.val
          rw [← Finset.prod_val T]
          rw [normalizedFactors_prod_eq T.val (fun g hg ↦ (hm g hg).1)]
          calc
            _ = T.val.map id := Multiset.map_congr rfl fun g hg ↦
              (normalize_eq_self_iff_monic (hm g hg).2.ne_zero).mpr (hm g hg).2
            _ = _ := Multiset.map_id _
        rw [hT]
        change q ∈ T ↔ _
        constructor
        · intro hq
          exact ⟨(hm q (Finset.mem_val.mpr hq)).1, (hm q (Finset.mem_val.mpr hq)).2, (Finset.mem_filter.mp hq).2⟩
        · rintro ⟨_, _, hq⟩
          refine Finset.mem_filter.mpr ⟨?_, hq⟩
          apply Multiset.mem_toFinset.mpr
          by_contra hnot
          have h := Multiset.count_eq_zero.mpr hnot
          exact hq (by rw [h, Nat.zero_mod])

theorem factors_sfdPart {p : ℕ} {f : F[X]} (hf_monic : f.Monic) :
    normalizedFactors (sfdPart p f) =
      ((normalizedFactors f).toFinset.filter
        (fun q ↦ (normalizedFactors f).count q % p ≠ 0)).val := by
          let T := (normalizedFactors f).toFinset.filter (fun q ↦ (normalizedFactors f).count q % p ≠ 0)
          have hm (g : F[X]) (hg : g ∈ T.val) : Irreducible g ∧ g.Monic := by
            have hz : g ∈ normalizedFactors f :=
              Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_val.mp hg)).1
            exact ⟨(Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp hz).1,
              (Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp hz).2.1⟩
          have hT : normalizedFactors (sfdPart p f) = T.val := by
            change normalizedFactors (T.prod id) = T.val
            rw [← Finset.prod_val T]
            rw [normalizedFactors_prod_eq T.val (fun g hg ↦ (hm g hg).1)]
            calc
              _ = T.val.map id := Multiset.map_congr rfl fun g hg ↦
                (normalize_eq_self_iff_monic (hm g hg).2.ne_zero).mpr (hm g hg).2
              _ = _ := Multiset.map_id _
          exact hT

theorem squarefree_sfdPart {p : ℕ} [Fact p.Prime] {f : F[X]} (hf_monic : f.Monic) :
    Squarefree (sfdPart p f) := by
      have hn : (sfdPart p f).Monic := by
        unfold sfdPart
        apply monic_prod_of_monic
        intro g hg
        exact (Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hg).1)).2.1
      rw [squarefree_iff_nodup_normalizedFactors hn.ne_zero, factors_sfdPart hf_monic]
      exact Finset.nodup _

theorem sfdPart_eq_radical_of_forall_count_ne_zero {p : ℕ} {f : F[X]}
    (hf_monic : f.Monic)
    (h : ∀ q ∈ normalizedFactors f, (normalizedFactors f).count q % p ≠ 0) :
    sfdPart p f = radical f := by
      unfold sfdPart radical primeFactors
      apply Finset.prod_congr
      · ext q
        rw [Finset.mem_filter]
        constructor
        · intro hq
          exact (@Multiset.mem_toFinset (F[X]) (Classical.decEq _) _ _).mpr (Multiset.mem_toFinset.mp hq.1)
        · intro hq
          have hm := (@Multiset.mem_toFinset (F[X]) (Classical.decEq _) _ _).mp hq
          exact ⟨Multiset.mem_toFinset.mpr hm, h q hm⟩
      · intro q _
        rfl

end Polynomial
