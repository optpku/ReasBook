/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_3_2_SquarefreePart
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Printed Theorem 20.4, PDF pages 545–546. -/
@[expose] public section
open scoped Classical
open Polynomial UniqueFactorizationMonoid ANTLocal.Ch20

namespace Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
  [Fact p.Prime] [CharP F p]

theorem div_gcd_derivative_eq_sfdPart {f : F[X]} (hf_monic : f.Monic)
    (hf_deg : 0 < f.natDegree) :
    f / monicGCD f f.derivative = sfdPart p f := by
      let d := EuclideanDomain.gcd f f.derivative
      let D := monicGCD f f.derivative
      let H := f / D
      have hdvdF : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
      have hd : d ≠ 0 := fun h ↦ hf_monic.ne_zero (zero_dvd_iff.mp (h ▸ hdvdF))
      have hlc : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
      have hDa : Associated D d :=
        associated_mul_unit_left d _ (isUnit_C.mpr (inv_ne_zero hlc).isUnit)
      have hDM : D.Monic := by
        change (d * C (d.leadingCoeff⁻¹)).Monic
        apply monic_mul_C_of_leadingCoeff_mul_eq_one
        exact mul_inv_cancel₀ hlc
      have hDdvd (g : F[X]) : g ∣ D ↔ g ∣ f ∧ g ∣ f.derivative := by
        constructor
        · intro h
          exact ⟨(h.trans hDa.dvd).trans hdvdF,
            (h.trans hDa.dvd).trans (EuclideanDomain.gcd_dvd_right _ _)⟩
        · rintro ⟨hf, hf'⟩
          exact (EuclideanDomain.dvd_gcd hf hf').trans hDa.dvd'
      have hHmul : H * D = f :=
        (mul_comm _ _).trans (EuclideanDomain.mul_div_cancel' hDM.ne_zero ((hDdvd D).mp dvd_rfl).1)
      have hHM : H.Monic := hDM.of_mul_monic_right (hHmul ▸ hf_monic)
      have hcounts (g : F[X]) : (normalizedFactors H).count g +
          (normalizedFactors D).count g = (normalizedFactors f).count g := by
        rw [← hHmul, normalizedFactors_mul hHM.ne_zero hDM.ne_zero, Multiset.count_add]
      have hSfdMonic : (sfdPart p f).Monic := by
        unfold sfdPart
        apply Polynomial.monic_prod_of_monic
        intro g hg
        exact (Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero |>.mp
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hg).1)).2.1
      apply eq_of_monic_of_associated hHM hSfdMonic
      apply (associated_iff_normalizedFactors_eq_normalizedFactors hHM.ne_zero hSfdMonic.ne_zero).mpr
      apply Multiset.ext.mpr
      intro g
      rw [factors_sfdPart hf_monic]
      let S := (normalizedFactors f).toFinset.filter
        (fun g ↦ (normalizedFactors f).count g % p ≠ 0)
      change (normalizedFactors H).count g = S.val.count g
      by_cases hgF : g ∈ normalizedFactors f
      · have ⟨hgi, hgM, _⟩ := (Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero).mp hgF
        have hgN : normalize g = g := (normalize_eq_self_iff_monic hgM.ne_zero).mpr hgM
        obtain ⟨k, a, hga, heq⟩ := WfDvdMonoid.max_power_factor hf_monic.ne_zero hgi
        have hkD : g ^ k ∣ f := ⟨a, heq⟩
        have hkND : ¬ g ^ (k+1) ∣ f := by
          rw [heq, pow_succ, (mul_dvd_mul_iff_left (pow_ne_zero _ hgi.ne_zero))]
          exact hga
        have hcf : (normalizedFactors f).count g = k :=
          count_normalizedFactors_eq hgi hgN hkD hkND
        have hk : 0 < k := hcf ▸ Multiset.count_pos.mpr hgF
        let b := C (k : F) * g.derivative * a + g * a.derivative
        have hderiv : f.derivative = g^(k-1) * b := by
          rw [heq, derivative_mul, derivative_pow]
          have hpow : g^k = g^(k-1) * g := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hpow]
          dsimp [b]
          ring
        have hsfd : g ∈ S.val ↔ k % p ≠ 0 := by
          change g ∈ S ↔ _
          dsimp [S]
          rw [Finset.mem_filter, hcf]
          exact ⟨And.right, fun h ↦ ⟨Multiset.mem_toFinset.mpr hgF, h⟩⟩
        by_cases hkZ : k % p = 0
        · have hC : (k : F) = 0 := (CharP.cast_eq_zero_iff F p k).mpr (Nat.dvd_iff_mod_eq_zero.mpr hkZ)
          have hf' : g^k ∣ f.derivative := by
            rw [hderiv]
            have hpow : g^k = g^(k-1) * g := by
              rw [← pow_succ, Nat.sub_add_cancel hk]
            rw [hpow]
            refine mul_dvd_mul_left _ ?_
            simp [b, hC]
          have hcD : (normalizedFactors D).count g = k :=
            count_normalizedFactors_eq hgi hgN ((hDdvd _).mpr ⟨hkD, hf'⟩)
              (fun h ↦ hkND ((hDdvd _).mp h).1)
          rw [Multiset.count_eq_zero.mpr (fun h ↦ ((hsfd.mp h) hkZ))]
          have hc := hcounts g
          omega
        · have hC : (k : F) ≠ 0 := fun h ↦ hkZ
            (Nat.dvd_iff_mod_eq_zero.mp ((CharP.cast_eq_zero_iff F p k).mp h))
          have hgsep : g.Separable := PerfectField.separable_of_irreducible hgi
          have hgd : ¬ g ∣ g.derivative := fun h ↦ hgi.not_isUnit (hgsep.isRelPrime.isUnit_of_dvd h)
          have hgb : ¬ g ∣ b := by
            intro h
            have hh := dvd_sub h (dvd_mul_right g a.derivative)
            have hprod : g ∣ C (k : F) * g.derivative * a := by
              simpa only [b, add_sub_cancel_right] using hh
            rcases (hgi.prime.dvd_mul.mp hprod) with h' | h'
            · rcases (hgi.prime.dvd_mul.mp h') with hu | hgd'
              · exact hgi.not_isUnit (isUnit_of_dvd_unit hu (isUnit_C.mpr hC.isUnit))
              · exact hgd hgd'
            · exact hga h'
          have hpk : g^(k-1) ∣ D := (hDdvd _).mpr
            ⟨(pow_dvd_pow g (Nat.sub_le k 1)).trans hkD, ⟨b, hderiv⟩⟩
          have hn : ¬ g ^ ((k-1)+1) ∣ D := by
            intro h
            have hf' := ((hDdvd _).mp h).2
            rw [hderiv, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hgi.ne_zero)] at hf'
            exact hgb hf'
          have hcD : (normalizedFactors D).count g = k-1 :=
            count_normalizedFactors_eq hgi hgN hpk hn
          rw [Multiset.count_eq_one_of_mem S.nodup (hsfd.mpr hkZ)]
          have hc := hcounts g
          omega
      · rw [Multiset.count_eq_zero.mpr (show g ∉ S.val from fun h ↦
          hgF (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_val.mp h)).1))]
        have hc := hcounts g
        rw [Multiset.count_eq_zero.mpr hgF] at hc
        omega

theorem div_gcd_derivative_eq_prod_factors_filter_prime {f : F[X]}
    (hf_monic : f.Monic) (hf_deg : 0 < f.natDegree) :
    f / monicGCD f f.derivative =
      ∏ g ∈ (normalizedFactors f).toFinset.filter
        (fun g ↦ (normalizedFactors f).count g % p ≠ 0), g :=
  div_gcd_derivative_eq_sfdPart hf_monic hf_deg

theorem dvd_div_gcd_derivative_iff_dvd_sfdPart {f q : F[X]} (hf_monic : f.Monic)
    (hf_deg : 0 < f.natDegree) (hq_monic : q.Monic) (hq_irreducible : Irreducible q)
    (hq_dvd : q ∣ f) :
    q ∣ f / monicGCD f f.derivative ↔ q ∣ sfdPart p f := by
  rw [div_gcd_derivative_eq_sfdPart hf_monic hf_deg]

/-- The literal formula on a displayed factorization with multiplicities. -/
theorem div_gcd_derivative_eq_selected_factor_product {r : ℕ}
    (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (g : Fin r → F[X]) (e : Fin r → ℕ)
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hDistinct : Function.Injective g)
    (he : ∀ i, 0 < e i) (hproduct : f = ∏ i, (g i) ^ (e i)) :
    f / monicGCD f f.derivative = ∏ i ∈ Finset.univ.filter (fun i ↦ e i % p ≠ 0), g i := by
      rw [div_gcd_derivative_eq_sfdPart hf hdeg]
      have hcounts (q : F[X]) : (normalizedFactors f).count q =
          ∑ i, if g i = q then e i else 0 := by
        rw [hproduct]
        change (normalizedFactors
          ((Finset.univ : Finset (Fin r)).val.map (fun i ↦ g i ^ e i)).prod).count q = _
        rw [normalizedFactors_multiset_prod, Multiset.map_map, Multiset.count_sum]
        · change (∑ i : Fin r, (normalizedFactors (g i ^ e i)).count q) = _
          apply Finset.sum_congr rfl
          intro i _
          rw [normalizedFactors_of_irreducible_pow (hg i).2,
            (normalize_eq_self_iff_monic (hg i).1.ne_zero).mpr (hg i).1,
            Multiset.count_replicate]
        · intro hz
          obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hz
          exact pow_ne_zero _ (hg i).1.ne_zero hi
      have hci (i : Fin r) : (normalizedFactors f).count (g i) = e i := by
        rw [hcounts]
        simp [hDistinct.eq_iff]
      unfold sfdPart
      symm
      refine Finset.prod_bij (fun i _ ↦ g i) ?_ (fun i _ j _ h ↦ hDistinct h) ?_ (fun _ _ ↦ rfl)
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ?_), ?_⟩
        · rw [hci]
          exact he i
        · simpa only [hci] using hi.2
      · intro q hq
        rw [Finset.mem_filter] at hq
        have hex : ∃ i, g i = q := by
          by_contra! hn
          have h0 : (normalizedFactors f).count q = 0 := by
            rw [hcounts]
            simp [hn]
          exact hq.2 (by simp [h0])
        obtain ⟨i, rfl⟩ := hex
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa only [hci] using hq.2

end Polynomial
