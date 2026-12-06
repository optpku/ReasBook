/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
instance sourceNatListMeasurable : MeasurableSpace (List ℕ) := ⊤
instance sourceNatListMeasurableSingleton : MeasurableSingletonClass (List ℕ) := ⟨by intro; trivial⟩
attribute [local instance] Classical.propDecidable

/-- Exactly the finite traces of RS: each fresh positive draw is at most the previous bound,
and the trace ends on the first1. -/
def sourceRSValid : ℕ → List ℕ → Prop
  | _, [] => False
  | m, a :: tail => 1 ≤ a ∧ a ≤ m ∧
      if a = 1 then tail = [] else sourceRSValid a tail

/-- Product of the actual uniform transition probabilities along the trace. -/
def sourceRSTraceWeight : ℕ → List ℕ → ℝ≥0∞
  | _, [] => 1
  | m, a :: tail => (m : ℝ≥0∞)⁻¹ * sourceRSTraceWeight a tail

abbrev SourceRSPath (m : ℕ) := {ns : List ℕ // sourceRSValid m ns}

/-- The multiplicities of the values 2 through m determine the descending trace. -/
abbrev RSTraceIndex (m : ℕ) := {j : ℕ // 2 ≤ j ∧ j ≤ m}

def sourceRSTraceIndexIcc (m : ℕ) : ↥(Finset.Icc 2 m) ≃ RSTraceIndex m :=
  Equiv.subtypeEquivRight fun _ => Finset.mem_Icc

abbrev sourceRSTraceIndexFintype (m : ℕ) : Fintype (RSTraceIndex m) :=
  Fintype.ofEquiv (↥(Finset.Icc 2 m)) (sourceRSTraceIndexIcc m)

attribute [local instance] sourceRSTraceIndexFintype

theorem sourceRSValid_iff_sorted (m : ℕ) (xs : List ℕ) :
    sourceRSValid m xs ↔
      xs.Pairwise (· ≥ ·) ∧ (∀ q ∈ xs, 1 ≤ q ∧ q ≤ m) ∧ xs.count 1 = 1 := by
  induction xs generalizing m with
  | nil => simp [sourceRSValid]
  | cons a ys ih =>
    by_cases h : a = 1
    · subst a
      constructor
      · intro hv
        change 1 ≤ 1 ∧ 1 ≤ m ∧ (if 1 = 1 then ys = [] else sourceRSValid 1 ys) at hv
        have hys : ys = [] := by simpa using hv.2.2
        subst ys
        simpa using hv.2.1
      · rintro ⟨ordered, bounds, hc⟩
        have hm := (bounds 1 (by simp)).2
        have ht : ys.count 1 = 0 := by simpa using hc
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons b bs =>
            have hb : b ≤ 1 := (List.pairwise_cons.mp ordered).1 b (by simp)
            have hb' := (bounds b (by simp)).1
            obtain rfl : b = 1 := by omega
            simp at ht
        simp [sourceRSValid, hm, hys]
    · simp only [sourceRSValid, if_neg h, ih, List.pairwise_cons]
      have hcount : (a :: ys).count 1 = ys.count 1 := by simp [h]
      rw [hcount]
      constructor
      · rintro ⟨ha, ham, hp, hbounds, hc⟩
        refine ⟨⟨fun q hq => (hbounds q hq).2, hp⟩, ?_, hc⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | ht
        · exact ⟨ha, ham⟩
        · exact ⟨(hbounds q ht).1, (hbounds q ht).2.trans ham⟩
      · rintro ⟨⟨hd, hs⟩, bounds, hc⟩
        exact ⟨(bounds a (by simp)).1, (bounds a (by simp)).2, hs,
          fun q hq => ⟨(bounds q (by simp [hq])).1, hd q hq⟩, hc⟩

def sourceRSTraceBag {m : ℕ} (e : RSTraceIndex m → ℕ) : Multiset ℕ :=
  {1} + (Finset.univ.val.map (fun j : RSTraceIndex m => Multiset.replicate (e j) j.val)).sum

theorem count_sourceRSTraceBag {m : ℕ} (e : RSTraceIndex m → ℕ) (q : ℕ) :
    (sourceRSTraceBag e).count q = if h : 2 ≤ q ∧ q ≤ m then e ⟨q,h⟩ else if q = 1 then 1 else 0 := by
  classical
  unfold sourceRSTraceBag
  rw [Multiset.count_add, Multiset.count_sum]
  change Multiset.count q {1} + (∑ j : RSTraceIndex m, Multiset.count q (Multiset.replicate (e j) j.val)) = _
  simp only [Multiset.count_replicate]
  by_cases h : 2 ≤ q ∧ q ≤ m
  · rw [dif_pos h, Finset.sum_eq_single (⟨q,h⟩ : RSTraceIndex m)]
    · have hn : q ≠ 1 := by omega
      simp [hn]
    · intro j _ hj
      have hr : j.val ≠ q := fun he => hj (Subtype.ext he)
      simp [hr]
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero]
    · by_cases hq : q = 1 <;> simp [hq]
    · intro j _
      have hj : j.val ≠ q := fun he => h (he ▸ j.property)
      simp [hj]

def sourceRSTraceOfCounts {m : ℕ} (hm : 1 ≤ m) (e : RSTraceIndex m → ℕ) : SourceRSPath m := by
  let l := (sourceRSTraceBag e).sort (· ≥ ·)
  have hc (q : ℕ) : l.count q = (sourceRSTraceBag e).count q := by
    rw [← Multiset.coe_count q l]
    simp [l]
  refine ⟨l, (sourceRSValid_iff_sorted _ _).2 ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩⟩
  · intro q hq
    have hcount := List.count_pos_iff.mpr hq
    rw [hc, count_sourceRSTraceBag] at hcount
    by_cases h : 2 ≤ q ∧ q ≤ m
    · omega
    · rw [dif_neg h] at hcount
      by_cases hx : q = 1
      · omega
      · simp [hx] at hcount
  · rw [hc, count_sourceRSTraceBag]
    simp

/-- The sorted trace is reconstructed uniquely from its multiplicities. -/
def sourceRSCountEquiv (m : ℕ) (hm : 1 ≤ m) : SourceRSPath m ≃ (RSTraceIndex m → ℕ) where
  toFun ns j := ns.val.count j.val
  invFun := sourceRSTraceOfCounts hm
  right_inv e := by
    funext j
    change ((sourceRSTraceBag e).sort (· ≥ ·)).count j.val = _
    rw [← Multiset.coe_count j.val ((sourceRSTraceBag e).sort (· ≥ ·))]
    rw [Multiset.sort_eq, count_sourceRSTraceBag, dif_pos j.property]
  left_inv ns := by
    apply Subtype.ext
    let e (j : RSTraceIndex m) := ns.val.count j.val
    change (sourceRSTraceBag e).sort (· ≥ ·) = ns.val
    have hs := (sourceRSValid_iff_sorted _ _).1 ns.property
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _) hs.1
    apply List.perm_iff_count.mpr
    intro q
    rw [← Multiset.coe_count q ((sourceRSTraceBag e).sort (· ≥ ·))]
    rw [Multiset.sort_eq, count_sourceRSTraceBag]
    by_cases h : 2 ≤ q ∧ q ≤ m
    · rw [dif_pos h]
    · rw [dif_neg h]
      by_cases hq : q = 1
      · simpa [hq] using hs.2.2.symm
      · have hn : q ∉ ns.val := by intro hx; have := hs.2.1 q hx; apply h; omega
        simp [hq, List.count_eq_zero.mpr hn]

private theorem traceWeight_list (m : ℕ) (xs : List ℕ) (h : sourceRSValid m xs) :
    sourceRSTraceWeight m xs = (m : ℝ≥0∞)⁻¹ * (xs.map fun (q : ℕ) => (q : ℝ≥0∞)⁻¹).prod := by
  induction xs generalizing m with
  | nil => exact (show False from h).elim
  | cons a tail ih =>
    by_cases ha : a = 1
    · subst a
      have ht : tail = [] := by simpa [sourceRSValid] using h.2.2
      subst tail
      simp [sourceRSTraceWeight]
    · have ht : sourceRSValid a tail := by simpa [ha] using h.2.2
      simp only [sourceRSTraceWeight, List.map_cons, List.prod_cons, ih a ht]

theorem sourceRSTraceWeight_count (m : ℕ) (ns : SourceRSPath m) :
    sourceRSTraceWeight m ns.val =
      (m : ℝ≥0∞)⁻¹ * ∏ j : RSTraceIndex m, (j.val : ℝ≥0∞)⁻¹ ^ ns.val.count j.val := by
  classical
  rw [traceWeight_list _ _ ns.property, Finset.prod_list_map_count]
  congr 1
  have hall := (sourceRSValid_iff_sorted _ _).1 ns.property
  have bound : ns.val.toFinset ⊆ Finset.Icc 1 m := fun q hq =>
    Finset.mem_Icc.mpr (hall.2.1 q (List.mem_toFinset.mp hq))
  have hm : 1 ≤ m := by
    have hq : 1 ∈ ns.val := List.count_pos_iff.mp (by rw [hall.2.2]; decide)
    exact (hall.2.1 1 hq).2
  have interval : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have replace : (∏ q ∈ ns.val.toFinset, (q : ℝ≥0∞)⁻¹ ^ ns.val.count q) =
      ∏ q ∈ Finset.Icc 1 m, (q : ℝ≥0∞)⁻¹ ^ ns.val.count q := by
    refine Finset.prod_subset bound ?_
    intro q _ hq
    rw [List.count_eq_zero.mpr (fun h => hq (List.mem_toFinset.mpr h)), pow_zero]
  rw [replace, interval, Finset.prod_insert (by simp), Nat.cast_one, inv_one, one_pow, one_mul]
  rw [← Finset.prod_coe_sort]
  exact Fintype.prod_equiv (sourceRSTraceIndexIcc m) _ _ fun _ => rfl

private theorem complement_inv_cast (n : ℕ) :
    1 - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
      (n : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let b : ℝ≥0∞ := (n + 1 : ℕ)
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hb' : b ≠ ∞ := ENNReal.natCast_ne_top _
  change 1 - b⁻¹ = (n : ℝ≥0∞) * b⁻¹
  calc
    _ = ((1 - b⁻¹) * b) * b⁻¹ := (ENNReal.mul_inv_cancel_right hb hb').symm
    _ = (n : ℝ≥0∞) * b⁻¹ := by
      rw [ENNReal.sub_mul (fun _ _ => hb'), one_mul, ENNReal.inv_mul_cancel hb hb']
      congr 1
      change ((n + 1 : ℕ) : ℝ≥0∞) - 1 = _
      simp [Nat.cast_add]

/-- The finite product in (9.6) telescopes to the initial uniform factor. -/
theorem sourceRSTelescope (m : ℕ) (hm : 1 ≤ m) :
    (∏ j : RSTraceIndex m, (1 - (j.val : ℝ≥0∞)⁻¹)) = (m : ℝ≥0∞)⁻¹ := by
  classical
  have hp : (∏ j : RSTraceIndex m, (1 - (j.val : ℝ≥0∞)⁻¹)) =
      ∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ≥0∞)⁻¹) := by
    exact (Finset.prod_subtype (p := fun j => 2 ≤ j ∧ j ≤ m) (Finset.Icc 2 m)
      (fun _ => Finset.mem_Icc) (fun j => (1 : ℝ≥0∞) - (j : ℝ≥0∞)⁻¹)).symm
  rw [hp]
  clear hp
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, complement_inv_cast]
    exact ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top _)

/-- The geometric law of the count of visits to an index j in (9.7). -/
def sourceRSVisitCountLaw (j : ℕ) (hj : 2 ≤ j) : PMF ℕ :=
  ⟨fun a => ((j : ℝ≥0∞)⁻¹)^a * (1 - (j : ℝ≥0∞)⁻¹), by
    apply ENNReal.summable.hasSum_iff.mpr
    have h : (1 : ℝ≥0∞) < j := by exact_mod_cast (show 1 < j by omega)
    have hinv : (j : ℝ≥0∞)⁻¹ < 1 := by simpa using (ENNReal.inv_lt_inv.mpr h)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.inv_mul_cancel ((tsub_pos_of_lt hinv).ne') (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]⟩

@[simp] theorem sourceRSVisitCountLaw_apply (j : ℕ) (hj : 2 ≤ j) (a : ℕ) :
    sourceRSVisitCountLaw j hj a = (j : ℝ≥0∞)^(-(a : ℤ)) * (1 - (j : ℝ≥0∞)⁻¹) := by
  change ((j : ℝ≥0∞)⁻¹)^a * _ = _
  rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]

/-- The independent geometric product measure for a full vector of visit counts. -/
def sourceRSVisitProduct (m : ℕ) : Measure (RSTraceIndex m → ℕ) :=
  Measure.pi (fun j : RSTraceIndex m => (sourceRSVisitCountLaw j.val j.property.1).toMeasure)

instance (m : ℕ) : IsProbabilityMeasure (sourceRSVisitProduct m) := by
  unfold sourceRSVisitProduct
  infer_instance

private theorem traceWeight_eq_product (m : ℕ) (hm : 1 ≤ m) (ns : SourceRSPath m) :
    sourceRSTraceWeight m ns.val =
      sourceRSVisitProduct m {sourceRSCountEquiv m hm ns} := by
  classical
  rw [sourceRSTraceWeight_count, sourceRSVisitProduct, Measure.pi_singleton, ← sourceRSTelescope m hm]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [mul_comm, ← Finset.prod_mul_distrib]
  rfl

def sourceRSPathLaw (m : ℕ) (hm : 1 ≤ m) : PMF (SourceRSPath m) :=
  ⟨fun ns => sourceRSTraceWeight m ns.val, by
    apply ENNReal.summable.hasSum_iff.mpr
    simp_rw [traceWeight_eq_product m hm]
    exact ((sourceRSCountEquiv m hm).tsum_eq (fun es => sourceRSVisitProduct m {es})).trans
      (sourceRSVisitProduct m).toPMF.tsum_coe⟩

def sourceRSCount {m : ℕ} (j : ℕ) (ns : SourceRSPath m) : ℕ := ns.val.count j

theorem sourceRSCountMeasure (m : ℕ) (hm : 1 ≤ m) :
    (sourceRSPathLaw m hm).toMeasure.map (sourceRSCountEquiv m hm) = sourceRSVisitProduct m := by
  classical
  let e := sourceRSCountEquiv m hm
  apply Measure.ext_of_singleton
  intro es
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _)]
  have pre : e ⁻¹' {es} = {e.symm es} := by ext ns; simp [← e.apply_eq_iff_eq]
  rw [pre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change sourceRSTraceWeight m (e.symm es).val = _
  rw [traceWeight_eq_product m hm]
  exact congrArg (fun z => sourceRSVisitProduct m {z}) (e.apply_symm_apply es)

private theorem visitCountMarginal (m : ℕ) (hm : 1 ≤ m) (j : RSTraceIndex m) :
    (sourceRSPathLaw m hm).toMeasure.map (sourceRSCount j.val) =
      (sourceRSVisitCountLaw j.val j.property.1).toMeasure := by
  let e := sourceRSCountEquiv m hm
  change (sourceRSPathLaw m hm).toMeasure.map ((fun f : RSTraceIndex m → ℕ => f j) ∘ e) = _
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_of_countable e), sourceRSCountMeasure]
  exact (measurePreserving_eval
    (fun k : RSTraceIndex m => (sourceRSVisitCountLaw k.val k.property.1).toMeasure) j).map_eq

theorem sourceRSVisitIndependence (m : ℕ) (hm : 1 ≤ m) :
    (∀ j : ℕ, 2 ≤ j → (∑' a : ℕ, (j : ℝ≥0∞)^(-(a : ℤ)) * (1 - (j : ℝ≥0∞)⁻¹)) = 1) ∧
    iIndepFun (fun j : RSTraceIndex m => sourceRSCount j.val) (sourceRSPathLaw m hm).toMeasure ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ m → ∀ a : ℕ,
      (sourceRSPathLaw m hm).toMeasure {ns | sourceRSCount j ns = a} =
        (j : ℝ≥0∞)^(-(a : ℤ)) * (1 - (j : ℝ≥0∞)⁻¹)) := by
  constructor
  · intro j hj
    simpa only [sourceRSVisitCountLaw_apply] using (sourceRSVisitCountLaw j hj).tsum_coe
  constructor
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun _ => (measurable_of_countable _).aemeasurable)).2
    change (sourceRSPathLaw m hm).toMeasure.map (sourceRSCountEquiv m hm) = _
    rw [sourceRSCountMeasure, sourceRSVisitProduct]
    congr
    funext j
    exact (visitCountMarginal m hm j).symm
  · intro j lo hi a
    have h := visitCountMarginal m hm ⟨j,lo,hi⟩
    change (sourceRSPathLaw m hm).toMeasure.map (sourceRSCount j) =
      (sourceRSVisitCountLaw j lo).toMeasure at h
    have present := congrArg (fun x : Measure ℕ => x ({a} : Set ℕ)) h
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at present
    exact present.trans (sourceRSVisitCountLaw_apply j lo a)

def sourceRSValue {m : ℕ} (i : ℕ) (ns : SourceRSPath m) : ℕ := ns.val[i]?.getD 1

def sourceRSPrimeCount {m : ℕ} (ns : SourceRSPath m) : ℕ :=
  (ns.val.filter Nat.Prime).length

def sourceRSExpectedPrimes (m : ℕ) : ℝ≥0∞ :=
  if hm : 1 ≤ m then ∫⁻ ns, (sourceRSPrimeCount ns : ℝ≥0∞) ∂(sourceRSPathLaw m hm).toMeasure else 0

def sourceRFNFactors {m : ℕ} (ns : SourceRSPath m) : List ℕ := ns.val.filter Nat.Prime

def sourceRFNTrialLaw (m : ℕ) [NeZero m] : PMF (SourceRSPath m × Fin m) :=
  (sourceRSPathLaw m (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))).bind fun ns =>
    (PMF.uniformOfFintype (Fin m)).map (fun x => (ns,x))

def sourceRFNAccept (m : ℕ) : Set (SourceRSPath m × Fin m) :=
  {o | (sourceRFNFactors o.1).prod ≤ m ∧ o.2.val + 1 ≤ (sourceRFNFactors o.1).prod}

theorem sourceRFNAccept_positive (m : ℕ) [NeZero m] :
    0 < (sourceRFNTrialLaw m).toMeasure (sourceRFNAccept m) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let ns : SourceRSPath m := ⟨[1], by simpa [sourceRSValid] using hm⟩
  let x : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hns : ns ∈ (sourceRSPathLaw m hm).support := by
    apply (PMF.mem_support_iff _ _).mpr
    change sourceRSTraceWeight m [1] ≠ 0
    simp [sourceRSTraceWeight, ENNReal.inv_eq_zero]
  have hmem : (ns, x) ∈ (sourceRFNTrialLaw m).support := by
    unfold sourceRFNTrialLaw
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨ns, hns, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩
  have haccepted : (ns, x) ∈ sourceRFNAccept m := by
    simp [ns, x, sourceRFNAccept, sourceRFNFactors, Nat.not_prime_one, hm]
  have hpositive : 0 < (sourceRFNTrialLaw m).toMeasure {(ns, x)} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact bot_lt_iff_ne_bot.mpr ((PMF.mem_support_iff _ _).mp hmem)
  exact hpositive.trans_le (measure_mono (Set.singleton_subset_iff.mpr haccepted))

def sourceRFNFinalLaw (m : ℕ) [NeZero m] : PMF (List ℕ) :=
  (sourceAcceptedLaw (sourceRFNTrialLaw m) (sourceRFNAccept m) (sourceRFNAccept_positive m)).map
    (fun o => sourceRFNFactors o.1)

def sourceGFactor (m : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)

end AntStatements.Ch9
