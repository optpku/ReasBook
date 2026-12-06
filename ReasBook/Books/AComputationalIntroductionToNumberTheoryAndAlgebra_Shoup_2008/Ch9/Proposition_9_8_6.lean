/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace AntStatements.Ch9

attribute [local instance] Classical.propDecidable

/-- The entries above a given bound come before the remaining entries of a descending path. -/
private theorem splitDescending (j : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·)) :
    xs.filter (fun a => j < a) ++ xs.filter (fun a => a ≤ j) = xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have h := List.pairwise_cons.mp hs
    by_cases hj : j < a
    · simp [hj, not_le.mpr hj, ih h.2]
    · have ha : a ≤ j := Nat.le_of_not_gt hj
      have hempty : tail.filter (fun a => j < a) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by
          simpa using not_lt.mpr ((h.1 b hb).trans ha)
      have hall : tail.filter (fun a => a ≤ j) = tail :=
        List.filter_eq_self.mpr fun b hb => by
          simpa using (h.1 b hb).trans ha
      simp [hj, ha, hempty, hall]

private theorem tailValid {m j : ℕ} (hj : 1 ≤ j) (ns : SourceRSPath m) :
    sourceRSValid j (ns.val.filter (fun a => a ≤ j)) := by
  have hs := (sourceRSValid_iff_sorted _ _).mp ns.property
  apply (sourceRSValid_iff_sorted _ _).mpr
  refine ⟨hs.1.filter _, ?_, ?_⟩
  · intro a ha
    rw [List.mem_filter] at ha
    exact ⟨(hs.2.1 a ha.1).1, by simpa using ha.2⟩
  · rw [List.count_filter (by simpa using hj)]
    exact hs.2.2

private def prependTrace {m j : ℕ} (hjm : j ≤ m) (pre : List ℕ)
    (hs : pre.Pairwise (· ≥ ·)) (hpre : ∀ a ∈ pre, j < a ∧ a ≤ m)
    (hj : 1 ≤ j) (tail : SourceRSPath j) : SourceRSPath m := by
  have ht := (sourceRSValid_iff_sorted _ _).mp tail.property
  refine ⟨pre ++ tail.val, (sourceRSValid_iff_sorted _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · exact List.pairwise_append.mpr ⟨hs, ht.1, fun a ha b hb =>
      ((ht.2.1 b hb).2.trans (hpre a ha).1.le)⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ⟨hj.trans (hpre a ha).1.le, (hpre a ha).2⟩
    · exact ⟨(ht.2.1 a ha).1, (ht.2.1 a ha).2.trans hjm⟩
  · have h1 : 1 ∉ pre := fun hp => by have := (hpre 1 hp).1; omega
    simp [List.count_eq_zero.mpr h1, ht.2.2]

private theorem prependTrace_injective {m j : ℕ} (hjm : j ≤ m) (pre : List ℕ)
    (hs : pre.Pairwise (· ≥ ·)) (hpre : ∀ a ∈ pre, j < a ∧ a ≤ m)
    (hj : 1 ≤ j) : Function.Injective (prependTrace hjm pre hs hpre hj) := by
  intro xs ys h
  apply Subtype.ext
  exact List.append_cancel_left (congrArg Subtype.val h)

/-- Mass on a set of embedded outcomes, when their pointwise weights differ by a fixed factor. -/
private theorem pmf_measure_image_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {p : PMF α} {q : PMF β} (f : α → β) (hf : Function.Injective f)
    {C : ℝ≥0∞} (hC : ∀ a, q (f a) = C * p a) (s : Set α) :
    q.toMeasure (f '' s) = C * p.toMeasure s := by
  rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum,
    ← tsum_subtype, ← tsum_subtype, ← ENNReal.tsum_mul_left,
    ← (Equiv.Set.image f s hf).tsum_eq (fun b => q b)]
  exact tsum_congr fun a => hC a


/-- The first draw of an unconditioned trace is uniform on the initial interval. -/
private theorem sourceRS_first_mass {j t : ℕ} (hj : 1 ≤ j) (ht : 1 ≤ t) (htj : t ≤ j) :
    (sourceRSPathLaw j hj).toMeasure {ns | sourceRSValue 0 ns = t} = (j : ℝ≥0∞)⁻¹ := by
  by_cases ht1 : t = 1
  · subst t
    let only : SourceRSPath j := ⟨[1], by simp [sourceRSValid, hj]⟩
    have hset : {ns : SourceRSPath j | sourceRSValue 0 ns = 1} = {only} := by
      ext ns
      constructor
      · intro hn
        change sourceRSValue 0 ns = 1 at hn
        obtain ⟨l, hl⟩ := ns
        cases l with
        | nil => exact (show False from hl).elim
        | cons a tail =>
          have ha : a = 1 := by simpa [sourceRSValue] using hn
          subst a
          have ht' : tail = [] := by simpa [sourceRSValid, hj] using hl
          subst tail
          rfl
      · rintro rfl
        rfl
    rw [hset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change sourceRSTraceWeight j [1] = _
    simp [sourceRSTraceWeight]
  · let f (tail : SourceRSPath t) : SourceRSPath j :=
      ⟨t :: tail.val, by simpa [sourceRSValid, ht, htj, ht1] using tail.property⟩
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact (List.cons.inj (congrArg Subtype.val h)).2
    have hevent : {ns : SourceRSPath j | sourceRSValue 0 ns = t} = f '' Set.univ := by
      ext ns
      constructor
      · intro hn
        change sourceRSValue 0 ns = t at hn
        obtain ⟨l, hl⟩ := ns
        cases l with
        | nil => exact (show False from hl).elim
        | cons a tail =>
          have ha : a = t := by simpa [sourceRSValue] using hn
          subst a
          have hl' : sourceRSValid t tail := by simpa [sourceRSValid, ht, htj, ht1] using hl
          exact ⟨⟨tail, hl'⟩, Set.mem_univ _, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    rw [hevent, pmf_measure_image_mul f hf (p := sourceRSPathLaw t ht) (fun _ => rfl),
      measure_univ, mul_one]

/-- Every count vector above the new bound fixes a single prefix, whose length
is the sum of those counts. Appending a path valid at the new bound gives
precisely all paths satisfying the conditioning event. -/
private theorem exists_conditioning_prefix {m j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m)
    (e : ↥(Finset.Icc (j + 1) m) → ℕ) :
    ∃ (pre : List ℕ) (ps : pre.Pairwise (· ≥ ·)) (pb : ∀ q ∈ pre, j < q ∧ q ≤ m),
      pre.length = (∑ k : ↥(Finset.Icc (j + 1) m), e k) ∧
      Set.range (prependTrace hjm pre ps pb (by omega)) =
        {ns : SourceRSPath m | ∀ k, sourceRSCount k.val ns = e k} := by
  let chosen (k : RSTraceIndex m) : ℕ :=
    if h : k.val ∈ Finset.Icc (j + 1) m then e ⟨k.val, h⟩ else 0
  let path := (sourceRSCountEquiv m (by omega)).symm chosen
  let pre := path.val.filter (fun q => j < q)
  have hs := (sourceRSValid_iff_sorted _ _).mp path.property
  have ps : pre.Pairwise (· ≥ ·) := hs.1.filter _
  have pb : ∀ q ∈ pre, j < q ∧ q ≤ m := by
    intro q hq
    obtain ⟨hq, hjq⟩ := List.mem_filter.mp hq
    exact ⟨by simpa using hjq, (hs.2.1 q hq).2⟩
  have count_pre (k : ↥(Finset.Icc (j + 1) m)) : pre.count k.val = e k := by
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp k.property
    have eq := congrFun ((sourceRSCountEquiv m (by omega)).apply_symm_apply chosen)
      (⟨k.val, by omega, hi⟩ : RSTraceIndex m)
    change path.val.count k.val = chosen ⟨k.val, by omega, hi⟩ at eq
    unfold pre
    rw [List.count_filter (by simp [show j < k.val by omega])]
    simpa [chosen, show j < k.val from lo, hi] using eq
  refine ⟨pre, ps, pb, ?_, ?_⟩
  · have sub : pre.toFinset ⊆ Finset.Icc (j + 1) m := fun q hq =>
      Finset.mem_Icc.mpr (pb q (List.mem_toFinset.mp hq))
    calc
      _ = ∑ q ∈ pre.toFinset, pre.count q := (List.sum_toFinset_count_eq_length _).symm
      _ = ∑ q ∈ Finset.Icc (j + 1) m, pre.count q :=
        Finset.sum_subset sub (fun _ _ hn => List.count_eq_zero.mpr (by simpa using hn))
      _ = ∑ k : ↥(Finset.Icc (j + 1) m), e k := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun k _ => count_pre k
  · ext ns
    constructor
    · rintro ⟨tail, rfl⟩
      intro k
      have hk : j < k.val := (Finset.mem_Icc.mp k.property).1
      have hzero : tail.val.count k.val = 0 := List.count_eq_zero.mpr fun hp =>
        (not_lt_of_ge (((sourceRSValid_iff_sorted _ _).mp tail.property).2.1 k.val hp).2) hk
      change (pre ++ tail.val).count k.val = e k
      rw [List.count_append, hzero, add_zero, count_pre]
    · intro hns
      let tail : SourceRSPath j := ⟨ns.val.filter (fun q => q ≤ j), tailValid (by omega) ns⟩
      refine ⟨tail, Subtype.ext ?_⟩
      have sorted := ((sourceRSValid_iff_sorted _ _).mp ns.property).1
      have pre_eq : pre = ns.val.filter (fun q => j < q) := by
        apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ps (sorted.filter _)
        apply List.perm_iff_count.mpr
        intro q
        by_cases hq : q ∈ Finset.Icc (j + 1) m
        · have hq' : j < q := (Finset.mem_Icc.mp hq).1
          rw [count_pre ⟨q, hq⟩, List.count_filter (by simpa using hq')]
          exact (hns ⟨q, hq⟩).symm
        · have hz : q ∉ pre := fun h => hq (Finset.mem_Icc.mpr (pb q h))
          have hr : q ∉ ns.val.filter (fun q => j < q) := fun h => by
            obtain ⟨hmem, hlo⟩ := List.mem_filter.mp h
            exact hq (Finset.mem_Icc.mpr ⟨by simpa using hlo,
              ((sourceRSValid_iff_sorted _ _).mp ns.property).2.1 q hmem |>.2⟩)
          rw [List.count_eq_zero.mpr hz, List.count_eq_zero.mpr hr]
      change pre ++ ns.val.filter (fun q => q ≤ j) = ns.val
      rw [pre_eq, splitDescending j sorted]


/-- Conditioning on all higher counts gives a uniform next draw and a geometric count. -/
theorem rs_later_count_conditional_law (m j : ℕ) (hm : 2 ≤ m) (hj : 2 ≤ j) (hjm : j ≤ m)
    (e : ↥(Finset.Icc (j + 1) m) → ℕ) :
    let μ := (sourceRSPathLaw m (by omega)).toMeasure
    let B := {ns : SourceRSPath m | ∀ k, sourceRSCount k.val ns = e k}
    let start := ∑ k : ↥(Finset.Icc (j + 1) m), e k
    (∀ t : ℕ, 1 ≤ t → t ≤ j →
      μ.real ({ns | sourceRSValue start ns = t} ∩ B) / μ.real B = 1 / j) ∧
    (∀ a : ℕ, μ.real ({ns | sourceRSCount j ns = a} ∩ B) / μ.real B =
      ((j : ℝ)⁻¹)^a * (1 - (j : ℝ)⁻¹)) := by
  obtain ⟨pre, ps, pb, pre_length, pre_range⟩ := exists_conditioning_prefix hj hjm e
  let f := prependTrace hjm pre ps pb (by omega)
  let p := sourceRSPathLaw j (by omega)
  let q := sourceRSPathLaw m (by omega)
  let B : Set (SourceRSPath m) := {ns | ∀ k, sourceRSCount k.val ns = e k}
  let C : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹ * (pre.map fun (a : ℕ) => (a : ℝ≥0∞)⁻¹).prod * j
  have hf : Function.Injective f := prependTrace_injective hjm pre ps pb (by omega)
  have weight (tail : SourceRSPath j) : q (f tail) = C * p tail := by
    change sourceRSTraceWeight m (f tail).val = C * sourceRSTraceWeight j tail.val
    rw [traceWeight_list _ _ (f tail).property, traceWeight_list _ _ tail.property]
    change (m : ℝ≥0∞)⁻¹ * ((pre ++ tail.val).map fun a : ℕ => (a : ℝ≥0∞)⁻¹).prod = _
    simp only [List.map_append, List.prod_append, C]
    have hj' : (j : ℝ≥0∞) ≠ 0 := by positivity
    have hjmul := ENNReal.mul_inv_cancel hj' (ENNReal.natCast_ne_top _)
    calc
      _ = (m : ℝ≥0∞)⁻¹ * (pre.map fun (a : ℕ) => (a : ℝ≥0∞)⁻¹).prod *
          ((j : ℝ≥0∞) * (j : ℝ≥0∞)⁻¹) * (tail.val.map fun (a : ℕ) => (a : ℝ≥0∞)⁻¹).prod := by
        rw [hjmul, mul_one, mul_assoc]
      _ = _ := by ac_rfl
  have probB : q.toMeasure B = C := by
    rw [← show Set.range f = B from pre_range, ← Set.image_univ,
      pmf_measure_image_mul f hf weight, measure_univ, mul_one]
  have hC : C ≠ 0 := by
    have hex : (pre.map fun (a : ℕ) => (a : ℝ≥0∞)⁻¹).prod ≠ 0 := by
      apply List.prod_ne_zero
      simp [List.mem_map, ENNReal.inv_eq_zero]
    simp [C, hex, ENNReal.inv_eq_zero, show j ≠ 0 by omega]
  have hCtop : C ≠ ∞ := by
    rw [← probB]
    exact measure_ne_top _ _
  have conditional (A : Set (SourceRSPath m)) :
      q.toMeasure.real (A ∩ B) / q.toMeasure.real B = p.toMeasure.real (f ⁻¹' A) := by
    have himage : A ∩ B = f '' (f ⁻¹' A) := by rw [Set.image_preimage_eq_inter_range, pre_range]
    rw [Measure.real, Measure.real, himage, pmf_measure_image_mul f hf weight, probB,
      ENNReal.toReal_mul]
    exact mul_div_cancel_left₀ _ ((ENNReal.toReal_pos hC hCtop).ne')
  constructor
  · intro t ht htj
    change q.toMeasure.real ({ns | sourceRSValue (∑ k : ↥(Finset.Icc (j + 1) m), e k) ns = t} ∩ B) /
      q.toMeasure.real B = _
    rw [conditional]
    have hpre : f ⁻¹' {ns | sourceRSValue (∑ k : ↥(Finset.Icc (j + 1) m), e k) ns = t} =
        {tail | sourceRSValue 0 tail = t} := by
      ext tail
      change ((pre ++ tail.val)[(∑ k : ↥(Finset.Icc (j + 1) m), e k)]?).getD 1 = t ↔
        (tail.val[0]?).getD 1 = t
      rw [← pre_length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rw [hpre, Measure.real, sourceRS_first_mass (by omega) ht htj, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
  · intro a
    change q.toMeasure.real ({ns | sourceRSCount j ns = a} ∩ B) / q.toMeasure.real B = _
    rw [conditional]
    have hpre : f ⁻¹' {ns | sourceRSCount j ns = a} = {tail | sourceRSCount j tail = a} := by
      ext tail
      change (pre ++ tail.val).count j = a ↔ tail.val.count j = a
      have hzero : pre.count j = 0 := List.count_eq_zero.mpr (fun h => (Nat.lt_irrefl j) (pb j h).1)
      rw [List.count_append, hzero, zero_add]
    have hjinv : (j : ℝ≥0∞)⁻¹ ≤ 1 := by
      have h : (1 : ℝ≥0∞) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      simpa using ENNReal.inv_le_inv.mpr h
    rw [hpre, Measure.real, (sourceRSVisitIndependence j (by omega)).2.2 j hj le_rfl a,
      ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hjinv ENNReal.one_ne_top]
    simp

end AntStatements.Ch9
