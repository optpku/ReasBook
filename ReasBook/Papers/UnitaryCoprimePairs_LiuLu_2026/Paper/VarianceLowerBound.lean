/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceCombinatorics
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_1_GcdPairCount
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite variance and projection lemmas for the paper's concrete sample.
The positivity theorem is for each fixed n. The uniform lower bound also
requires a quantitative lower bound for the variance of the row means. -/

open MeasureTheory ProbabilityTheory
namespace Paper
namespace VarianceLowerBound

open LocalProofExtensions VarianceCombinatorics

/-- Each of the paper's three pair operations returns a on the positive diagonal. -/
theorem pairGCD_self (kind : PairKind) (a : ℕ) (ha : 0 < a) : pairGCD kind a a = a := by
  cases kind with
  | gcd => simp [pairGCD]
  | semi =>
    change Nat.gcdSemi a a = a
    exact Nat.le_antisymm
      (Nat.le_of_dvd ha (Nat.gcdSemi_dvd a a))
      (Nat.le_gcdSemi dvd_rfl ((Nat.mem_unitaryDivisors a a).mp
        (Nat.self_mem_unitaryDivisors a ha.ne')))
  | unitary => exact Nat.gcdUnitary_self a ha.ne'

/-- The count on a constant sample is either the full ordered-pair count or zero. -/
theorem count_constant (kind : PairKind) (l m n : ℕ) (a : Fin n) :
    count kind l m n (fun _ ↦ a) =
      if a.val+1 = l then ((m*(m-1):ℕ):ℝ) else 0 := by
  have hcard : (distinctPairs m).card = m*(m-1) := card_distinctIndexPairs m
  rw [count_eq_sum_distinctPairs]
  have hdiag := pairGCD_self kind (a.val+1) (Nat.succ_pos _)
  by_cases ha : a.val+1 = l
  · have hd : pairGCD kind l l = l := by simpa only [ha] using hdiag
    simp [indicator, value, hd, ha, hcard, nsmul_eq_mul]
  · simp [indicator, value, hdiag, ha]

/-- A function taking two different values has strictly positive finite variance. -/
theorem average_centered_square_pos {m n : ℕ} (hn : 0 < n) (f : Sample m n → ℝ)
    (x y : Sample m n) (hxy : f x ≠ f y) :
    0 < average (fun z ↦ (f z - average f)^2) := by
  have hw : ∃ z : Sample m n, f z ≠ average f := by
    by_cases hx : f x = average f
    · exact ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hw
  have hsingle : (f z - average f)^2 ≤ ∑ x : Sample m n, (f x - average f)^2 :=
    Finset.single_le_sum (fun a _ ↦ sq_nonneg (f a - average f)) (Finset.mem_univ z)
  have hsum : 0 < ∑ x : Sample m n, (f x - average f)^2 :=
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)).trans_le hsingle
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  exact div_pos hsum (pow_pos hnR _)

/-- Both statistics have positive variance for every n in the stated range.
Use the constant sample l and the constant sample at a distinct valid value. -/
theorem variance_pos (kind : PairKind) (l m n : ℕ) (hl : 0 < l) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hln : l ≤ n) : 0 < variance kind l m n := by
  let a : Fin n := ⟨l-1, by omega⟩
  let b : Fin n := ⟨if l = 1 then 1 else 0, by split_ifs <;> omega⟩
  have ha : a.val+1 = l := by dsimp [a]; omega
  have hb : b.val+1 ≠ l := by dsimp [b]; split_ifs <;> omega
  have hc : (0:ℝ) < ((m*(m-1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < m by omega) (show 0 < m-1 by omega)
  have hne : count kind l m n (fun _ ↦ a) ≠ count kind l m n (fun _ ↦ b) := by
    rw [count_constant kind l m n a, count_constant kind l m n b, if_pos ha, if_neg hb]
    exact hc.ne'
  exact average_centered_square_pos (by omega) (count kind l m n)
    (fun _ ↦ a) (fun _ ↦ b) hne

/-- If g is a centered orthogonal projection of f, its squared norm is a
lower bound for the centered square of f. This is the finite residual-square
argument used by the first-order projection method. -/
theorem projection_variance_le {m n : ℕ} (f g : Sample m n → ℝ)
    (hg : average g = 0)
    (hfg : average (fun x ↦ f x * g x) = average (fun x ↦ g x ^ 2)) :
    average (fun x ↦ g x ^ 2) ≤ average (fun x ↦ (f x - average f)^2) := by
  have hcross : average (fun x ↦ (f x - average f)*g x) =
      average (fun x ↦ g x^2) := by
    calc
      _ = average (fun x ↦ f x*g x - g x*average f) := by
        congr 1
        funext x
        ring
      _ = _ := by rw [average_sub, average_mul_const, hg, hfg]; ring
  have hnonneg : 0 ≤ average (fun x ↦ (f x - average f - g x)^2) := by
    unfold average
    exact div_nonneg (Finset.sum_nonneg (fun x _ ↦ sq_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hres : average (fun x ↦ (f x - average f - g x)^2) =
      average (fun x ↦ (f x - average f)^2) - average (fun x ↦ g x^2) := by
    calc
      _ = average (fun x ↦ (f x-average f)^2 - ((f x-average f)*g x)*2 + g x^2) := by
        congr 1
        funext x
        ring
      _ = _ := by rw [average_add, average_sub, average_mul_const, hcross]; ring
  rw [hres] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Uniform mean over one value coordinate. -/
noncomputable def coordinateAverage (n : ℕ) (f : Fin n → ℝ) : ℝ :=
  (∑ a, f a) / (n:ℝ)

/-- Coordinate means are integrals for the very same uniform law as in the sample. -/
theorem coordinateAverage_eq_integral (n : ℕ) (f : Fin n → ℝ) :
    coordinateAverage n f = ∫ x, f x ∂uniformOn (Set.univ : Set (Fin n)) := by
  have hcard : Measure.count (Set.univ : Set (Fin n)) = (n:ENNReal) := by
    simpa using Measure.count_apply_finset (Finset.univ : Finset (Fin n))
  unfold coordinateAverage
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ,
    integral_smul_measure, integral_count, hcard]
  simp [div_eq_mul_inv, mul_comm]

/-- The actual coordinates before shifting their integer values are independent. -/
theorem iIndepFun_sample_coords (m n : ℕ) (hn : 0 < n) :
    iIndepFun (fun i : Fin m ↦ fun x : Sample m n ↦ x i)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [sampleLaw_eq_pi]
  exact iIndepFun_pi (fun _ ↦ (measurable_id : Measurable (id : Fin n → Fin n)).aemeasurable)

/-- The exact single-coordinate marginal of the finite sample. -/
theorem sample_map_coordinate (m n : ℕ) (hn : 0 < n) (i : Fin m) :
    (sampleLaw m n hn : Measure (Sample m n)).map (fun x ↦ x i) =
      uniformOn (Set.univ : Set (Fin n)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [sampleLaw_eq_pi]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n))) i).map_eq

/-- The finite average of a function of one coordinate is its coordinate mean. -/
theorem average_coordinate (m n : ℕ) (hn : 0 < n) (i : Fin m) (f : Fin n → ℝ) :
    average (fun x : Sample m n ↦ f (x i)) = coordinateAverage n f := by
  rw [average_eq_integral_sampleLaw m n hn, coordinateAverage_eq_integral,
    ← sample_map_coordinate m n hn i]
  exact (integral_map (measurable_of_finite (fun x : Sample m n ↦ x i)).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable).symm

/-- The finite average of a function of two distinct coordinates is the
iterated uniform mean, for every real-valued function on the finite grid. -/
theorem average_pair_coordinates (m n : ℕ) (hn : 0 < n) (i j : Fin m) (hij : i ≠ j)
    (f : Fin n → Fin n → ℝ) :
    average (fun x : Sample m n ↦ f (x i) (x j)) =
      coordinateAverage n (fun a ↦ coordinateAverage n (f a)) := by
  let μ := uniformOn (Set.univ : Set (Fin n))
  let P := (sampleLaw m n hn : Measure (Sample m n))
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let F : Fin n × Fin n → ℝ := fun z ↦ f z.1 z.2
  have hi := (measurable_of_finite (fun x : Sample m n ↦ x i)).aemeasurable (μ := P)
  have hj := (measurable_of_finite (fun x : Sample m n ↦ x j)).aemeasurable (μ := P)
  have hmap : P.map (fun x ↦ (x i,x j)) = μ.prod μ := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hi hj).mp
      ((iIndepFun_sample_coords m n hn).indepFun hij)
    rw [sample_map_coordinate m n hn i, sample_map_coordinate m n hn j] at h
    exact h
  rw [average_eq_integral_sampleLaw m n hn]
  calc
    (∫ x, f (x i) (x j) ∂P) = ∫ z, F z ∂P.map (fun x ↦ (x i,x j)) :=
      (integral_map (measurable_of_finite (fun x : Sample m n ↦ (x i,x j))).aemeasurable
        (measurable_of_finite F).aestronglyMeasurable).symm
    _ = ∫ a, ∫ b, f a b ∂μ ∂μ := by
      rw [hmap]
      exact integral_prod F Integrable.of_finite
    _ = _ := by simp_rw [coordinateAverage_eq_integral] <;> rfl

end VarianceLowerBound
end Paper
