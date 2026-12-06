/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-! Exact probabilities of the prime factors and the independent acceptance draw in algorithm RFN. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AntStatements.Ch9

attribute [local instance] sourceRSTraceIndexFintype Classical.propDecidable

private theorem sourceRFNFactors_prime {m : ℕ} (ns : SourceRSPath m) (p : ℕ)
    (hp : p ∈ sourceRFNFactors ns) : p.Prime :=
  of_decide_eq_true (List.mem_filter.mp hp).2

private theorem sourceRFNFactors_pos {m : ℕ} (ns : SourceRSPath m) :
    0 < (sourceRFNFactors ns).prod :=
  List.prod_pos fun p hp ↦ (sourceRFNFactors_prime ns p hp).pos

private theorem sourceRFNFactors_bound {m : ℕ} (ns : SourceRSPath m) (p : ℕ)
    (hp : p ∈ sourceRFNFactors ns) : p ≤ m :=
  ((sourceRSValid_iff_sorted m ns.val).1 ns.property).2.1 p (List.mem_filter.mp hp).1 |>.2

private theorem sourceRFNFactors_count {m : ℕ} (ns : SourceRSPath m) {p : ℕ} (hp : p.Prime) :
    (sourceRFNFactors ns).count p = sourceRSCount p ns := by
  unfold sourceRFNFactors sourceRSCount
  exact List.count_filter (by simpa using hp)

private theorem sourceRFNFactors_prod_iff {m t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m)
    (ns : SourceRSPath m) :
    (sourceRFNFactors ns).prod = t ↔
      ∀ j : RSTraceIndex m, j.val.Prime → sourceRSCount j.val ns = t.factorization j.val := by
  constructor
  · intro h j hj
    rw [← sourceRFNFactors_count ns hj, ← Nat.primeFactorsList_count_eq]
    exact (List.perm_iff_count.mp
      (Nat.primeFactorsList_unique h (sourceRFNFactors_prime ns))) j.val
  · intro h
    rw [← Nat.prod_primeFactorsList (by omega : t ≠ 0)]
    apply List.Perm.prod_eq
    apply List.perm_iff_count.mpr
    intro q
    by_cases hq : q.Prime ∧ q ≤ m
    · rw [sourceRFNFactors_count ns hq.1, Nat.primeFactorsList_count_eq]
      exact h ⟨q, hq.1.two_le, hq.2⟩ hq.1
    · have noFactor : q ∉ sourceRFNFactors ns := fun hmem ↦
        hq ⟨sourceRFNFactors_prime ns q hmem, sourceRFNFactors_bound ns q hmem⟩
      have noPrimeFactor : q ∉ t.primeFactorsList := fun hmem ↦
        hq ⟨Nat.prime_of_mem_primeFactorsList hmem,
          (Nat.le_of_dvd (by omega : 0 < t) (Nat.dvd_of_mem_primeFactorsList hmem)).trans htm⟩
      rw [List.count_eq_zero.mpr noFactor, List.count_eq_zero.mpr noPrimeFactor]

private def sourceRFNPrimeIndices (m : ℕ) : Finset (RSTraceIndex m) :=
  Finset.univ.filter fun j => j.val.Prime

private theorem sourceRFNPrimeIndices_prod (m : ℕ) (f : ℕ → ℝ≥0∞) :
    (∏ j ∈ sourceRFNPrimeIndices m, f j.val) =
      ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, f p := by
  classical
  refine Finset.prod_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := j.property.2; omega),
      (Finset.mem_filter.mp hj).2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro q hq
    obtain ⟨hq, hprime⟩ := Finset.mem_filter.mp hq
    exact ⟨⟨q, hprime.two_le, by have := Finset.mem_range.mp hq; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprime⟩, rfl⟩
  · intro j hj
    rfl

def sourceRFNGFactor (m : ℕ) : ℝ≥0∞ :=
  ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 - (p : ℝ≥0∞)⁻¹)

private theorem sourceRFNPrimeIndices_pow (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (∏ j ∈ sourceRFNPrimeIndices m, (j.val : ℝ≥0∞) ^ t.factorization j.val) = (t : ℝ≥0∞) := by
  classical
  rw [sourceRFNPrimeIndices_prod m (fun p => (p : ℝ≥0∞) ^ t.factorization p)]
  have subset : t.factorization.support ⊆ (Finset.range (m + 1)).filter Nat.Prime := by
    intro p hp
    have hf : t.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hprime : p.Prime := by
      by_contra! hn
      exact hf (Nat.factorization_eq_zero_of_not_prime t hn)
    have hmem : p ∈ t.primeFactorsList := List.count_pos_iff.mp (by
      rw [Nat.primeFactorsList_count_eq]; omega)
    have hle := (Nat.le_of_dvd (by omega : 0 < t) (Nat.dvd_of_mem_primeFactorsList hmem)).trans htm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  rw [← Finset.prod_subset subset (fun p _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, pow_zero])]
  exact_mod_cast Nat.prod_factorization_pow_eq_self (by omega : t ≠ 0)

/-- The product of the prime visits has mass `g(m)/t` for `1 ≤ t ≤ m`. -/
theorem sourceRFN_product_mass (m : ℕ) (hm : 1 ≤ m) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (sourceRSPathLaw m hm).toMeasure {ns | (sourceRFNFactors ns).prod = t} =
      sourceRFNGFactor m / (t : ℝ≥0∞) := by
  classical
  let e := sourceRSCountEquiv m hm
  let C : Set (RSTraceIndex m → ℕ) :=
    ((sourceRFNPrimeIndices m : Finset (RSTraceIndex m)) : Set (RSTraceIndex m)).pi
      (fun j => {t.factorization j.val})
  have fiber : {ns : SourceRSPath m | (sourceRFNFactors ns).prod = t} = e ⁻¹' C := by
    ext ns
    rw [Set.mem_setOf_eq, sourceRFNFactors_prod_iff ht htm, Set.mem_preimage, Set.mem_pi]
    simp only [sourceRFNPrimeIndices, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    rfl
  rw [fiber, ← Measure.map_apply (measurable_of_countable e) (Set.to_countable C).measurableSet]
  rw [show (sourceRSPathLaw m hm).toMeasure.map e = sourceRSVisitProduct m from sourceRSCountMeasure m hm]
  unfold C sourceRSVisitProduct
  rw [Measure.pi_pi_finset]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), sourceRSVisitCountLaw_apply,
    ENNReal.zpow_neg, zpow_natCast]
  have finitePowers : ((sourceRFNPrimeIndices m : Finset (RSTraceIndex m)) : Set (RSTraceIndex m)).Pairwise
      fun i j => (i.val : ℝ≥0∞) ^ t.factorization i.val ≠ 0 ∨
        (j.val : ℝ≥0∞) ^ t.factorization j.val ≠ ∞ :=
    fun _ _ _ _ _ ↦ Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  rw [Finset.prod_mul_distrib, ← ENNReal.prod_inv_distrib finitePowers,
    sourceRFNPrimeIndices_pow m t ht htm,
    sourceRFNPrimeIndices_prod m (fun p => 1 - (p : ℝ≥0∞)⁻¹)]
  simp [sourceRFNGFactor, div_eq_mul_inv, mul_comm]

private theorem sourceRFN_uniform_threshold (m : ℕ) [NeZero m] (t : ℕ) (htm : t ≤ m) :
    (PMF.uniformOfFintype (Fin m)).toMeasure {x | x.val + 1 ≤ t} =
      (t : ℝ≥0∞) / (m : ℝ≥0∞) := by
  classical
  have card : (Finset.univ.filter fun x : Fin m => x.val + 1 ≤ t).card = t := by
    by_cases ht : t < m
    · let b : Fin m := ⟨t, ht⟩
      have eq : (Finset.univ.filter fun x : Fin m => x.val + 1 ≤ t) = Finset.Iio b := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        change x.val + 1 ≤ t ↔ x.val < t
        omega
      rw [eq, Fin.card_Iio]
    · obtain rfl : t = m := by omega
      rw [Finset.filter_true_of_mem (fun x _ => by have := x.isLt; omega), Finset.card_univ, Fintype.card_fin]
  let s := Finset.univ.filter fun x : Fin m => x.val + 1 ≤ t
  have hs (x : Fin m) : x ∈ s ↔ x ∈ {x : Fin m | x.val + 1 ≤ t} := by
    simp [s]
  rw [PMF.toMeasure_apply_eq_tsum, tsum_eq_sum (s := s)]
  · have mass : ∀ x ∈ s, Set.indicator {x : Fin m | x.val + 1 ≤ t}
          (PMF.uniformOfFintype (Fin m)) x = (m : ℝ≥0∞)⁻¹ := by
      intro x hx
      rw [Set.indicator_of_mem ((hs x).1 hx), PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_congr rfl mass, Finset.sum_const, nsmul_eq_mul, card, div_eq_mul_inv]
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx ((hs x).2 h)) _

private theorem sourceRFNTrial_rectangle (m : ℕ) [NeZero m] (A : Set (SourceRSPath m))
    (B : Set (Fin m)) :
    (sourceRFNTrialLaw m).toMeasure (A ×ˢ B) =
      (sourceRSPathLaw m (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))).toMeasure A *
        (PMF.uniformOfFintype (Fin m)).toMeasure B := by
  classical
  let p := sourceRSPathLaw m (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  let q := PMF.uniformOfFintype (Fin m)
  let R := A ×ˢ B
  have hR : MeasurableSet R := (Set.to_countable R).measurableSet
  change (p.bind (fun ns => q.map (fun x => (ns, x)))).toMeasure R = _
  rw [PMF.toMeasure_bind_apply _ _ _ hR, p.toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro ns
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hR]
  by_cases h : ns ∈ A
  · have eq : (fun x : Fin m => (ns, x)) ⁻¹' R = B := by
      ext x
      simp [R,h]
    rw [eq, Set.indicator_of_mem h]
  · have eq : (fun x : Fin m => (ns, x)) ⁻¹' R = ∅ := by
      ext x
      simp [R,h]
    simp [eq, h]

/-- The trial product before checking the independent acceptance threshold. -/
def sourceRFNTrialProduct (m t : ℕ) : Set (SourceRSPath m × Fin m) :=
  {o | (sourceRFNFactors o.1).prod = t}

theorem sourceRFN_trial_product_mass (m : ℕ) [NeZero m] (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (sourceRFNTrialLaw m).toMeasure (sourceRFNTrialProduct m t) = sourceRFNGFactor m / t := by
  have rect : sourceRFNTrialProduct m t =
      {ns : SourceRSPath m | (sourceRFNFactors ns).prod = t} ×ˢ (Set.univ : Set (Fin m)) := by
    ext o
    simp [sourceRFNTrialProduct]
  rw [rect, sourceRFNTrial_rectangle, measure_univ, mul_one, sourceRFN_product_mass _ _ _ ht htm]

/-- Before conditioning, every eligible output product has the same accepted mass. -/
theorem sourceRFN_accepted_product_mass (m : ℕ) [NeZero m] (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (sourceRFNTrialLaw m).toMeasure (sourceRFNAccept m ∩ sourceRFNTrialProduct m t) =
      sourceRFNGFactor m / m := by
  have rect : sourceRFNAccept m ∩ sourceRFNTrialProduct m t =
      {ns | (sourceRFNFactors ns).prod = t} ×ˢ {x | x.val + 1 ≤ t} := by
    ext o
    rcases o with ⟨ns,x⟩
    change ((sourceRFNFactors ns).prod ≤ m ∧ x.val + 1 ≤ (sourceRFNFactors ns).prod) ∧
        (sourceRFNFactors ns).prod = t ↔
      (sourceRFNFactors ns).prod = t ∧ x.val + 1 ≤ t
    constructor
    · rintro ⟨⟨_, h⟩, eq⟩
      exact ⟨eq, eq ▸ h⟩
    · rintro ⟨eq, h⟩
      exact ⟨⟨eq.symm ▸ htm, eq.symm ▸ h⟩, eq⟩
  rw [rect, sourceRFNTrial_rectangle, sourceRFN_product_mass _ _ _ ht htm,
    sourceRFN_uniform_threshold m t htm]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [← mul_assoc ((t : ℝ≥0∞)⁻¹) t, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
    one_mul]

/-- The total chance of acceptance is the product of the geometric normalization factors. -/
theorem sourceRFN_accept_mass (m : ℕ) [NeZero m] :
    (sourceRFNTrialLaw m).toMeasure (sourceRFNAccept m) = sourceRFNGFactor m := by
  classical
  let s := Finset.Icc 1 m
  let E := fun t => sourceRFNAccept m ∩ sourceRFNTrialProduct m t
  have Eunion : sourceRFNAccept m = ⋃ t ∈ s, E t := by
    ext o
    simp only [Set.mem_iUnion]
    constructor
    · intro ho
      refine ⟨(sourceRFNFactors o.1).prod, ?_, ho, rfl⟩
      exact Finset.mem_Icc.mpr ⟨sourceRFNFactors_pos o.1, ho.1⟩
    · rintro ⟨t, ht, ho, _⟩
      exact ho
  have disj : Set.PairwiseDisjoint (↑s) E := by
    intro x _ y _ hxy
    change Disjoint (E x) (E y)
    rw [Set.disjoint_left]
    intro o hx hy
    exact hxy (hx.2.symm.trans hy.2)
  rw [Eunion, measure_biUnion_finset disj (fun b _ => (Set.to_countable (E b)).measurableSet)]
  have oneMass (t : ℕ) (ht : t ∈ s) :
      (sourceRFNTrialLaw m).toMeasure (E t) = sourceRFNGFactor m / m :=
    sourceRFN_accepted_product_mass m t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  rw [Finset.sum_congr rfl oneMass, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  exact ENNReal.mul_div_cancel (by exact_mod_cast (NeZero.ne m)) (ENNReal.natCast_ne_top _)

theorem sourceRFNGFactor_toReal (m : ℕ) : (sourceRFNGFactor m).toReal = sourceGFactor m := by
  unfold sourceRFNGFactor sourceGFactor
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp'.one_lt.le
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp1) ENNReal.one_ne_top]
  simp [ENNReal.toReal_natCast]

end AntStatements.Ch9
