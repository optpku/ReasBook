/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBound

/-! The first-order projection of the actual ordered-pair count. A lower
bound for the one-coordinate row variance transfers to an m^3 bound. -/
open MeasureTheory ProbabilityTheory
namespace Paper
namespace VarianceLowerBound

open LocalProofExtensions VarianceCombinatorics

private theorem coordinateAverage_const (n : ℕ) (hn : 0 < n) (c : ℝ) :
    coordinateAverage n (fun _ ↦ c) = c := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [coordinateAverage_eq_integral]
  simp

private theorem coordinateAverage_add (n : ℕ) (f g : Fin n → ℝ) :
    coordinateAverage n (fun a ↦ f a+g a) = coordinateAverage n f+coordinateAverage n g := by
  simp only [coordinateAverage, Finset.sum_add_distrib, add_div]

private theorem coordinateAverage_sub (n : ℕ) (f g : Fin n → ℝ) :
    coordinateAverage n (fun a ↦ f a-g a) = coordinateAverage n f-coordinateAverage n g := by
  simp only [coordinateAverage, Finset.sum_sub_distrib, sub_div]

private theorem coordinateAverage_mul_const (n : ℕ) (f : Fin n → ℝ) (c : ℝ) :
    coordinateAverage n (fun a ↦ f a*c) = coordinateAverage n f*c := by
  unfold coordinateAverage
  rw [← Finset.sum_mul]
  ring

private theorem coordinateAverage_const_mul (n : ℕ) (f : Fin n → ℝ) (c : ℝ) :
    coordinateAverage n (fun a ↦ c*f a) = c*coordinateAverage n f := by
  simpa only [mul_comm] using coordinateAverage_mul_const n f c

private theorem average_const_mul {m n : ℕ} (f : Sample m n → ℝ) (c : ℝ) :
    average (fun x ↦ c*f x) = c*average f := by
  simpa only [mul_comm] using average_mul_const f c

/-- The ordered kernel as a function of two finite values. -/
noncomputable def directedKernel (kind : PairKind) (l : ℕ) {n : ℕ} (a b : Fin n) : ℝ :=
  if pairGCD kind (a.val+1) (b.val+1) = l then 1 else 0

/-- A single observation can appear at either endpoint of the ordered pair. -/
noncomputable def rowMean (kind : PairKind) (l n : ℕ) (a : Fin n) : ℝ :=
  coordinateAverage n (directedKernel kind l a) +
    coordinateAverage n (fun b ↦ directedKernel kind l b a)

noncomputable def centeredRow (kind : PairKind) (l n : ℕ) (a : Fin n) : ℝ :=
  rowMean kind l n a - coordinateAverage n (rowMean kind l n)

noncomputable def rowVariance (kind : PairKind) (l n : ℕ) : ℝ :=
  coordinateAverage n (fun a ↦ centeredRow kind l n a ^ 2)

@[simp] theorem centeredRow_mean_zero (kind : PairKind) (l n : ℕ) (hn : 0 < n) :
    coordinateAverage n (centeredRow kind l n) = 0 := by
  unfold centeredRow
  rw [coordinateAverage_sub, coordinateAverage_const n hn, sub_self]

private theorem centeredRow_moment (kind : PairKind) (l n : ℕ) (hn : 0 < n) :
    coordinateAverage n (fun a ↦ rowMean kind l n a*centeredRow kind l n a) =
      rowVariance kind l n := by
  let g := centeredRow kind l n
  let θ := coordinateAverage n (rowMean kind l n)
  have hg : coordinateAverage n g = 0 := centeredRow_mean_zero kind l n hn
  calc
    _ = coordinateAverage n (fun a ↦ g a^2 + g a*θ) := by
      congr 1
      funext a
      dsimp [g, centeredRow, θ]
      ring
    _ = _ := by rw [coordinateAverage_add, coordinateAverage_mul_const, hg, zero_mul, add_zero] <;> rfl

private theorem average_pair_times_disjoint_coordinate (m n : ℕ) (hn : 0 < n)
    (i j r : Fin m) (hir : i ≠ r) (hjr : j ≠ r) (k : Fin n → Fin n → ℝ) (g : Fin n → ℝ) :
    average (fun x : Sample m n ↦ k (x i) (x j)*g (x r)) =
      average (fun x : Sample m n ↦ k (x i) (x j)) * coordinateAverage n g := by
  let P := (sampleLaw m n hn : Measure (Sample m n))
  let K : Fin n × Fin n → ℝ := fun a ↦ k a.1 a.2
  have hind := (iIndepFun_sample_coords m n hn).indepFun_prodMk
    (fun i ↦ measurable_of_finite (fun x : Sample m n ↦ x i)) i j r hir hjr
  have h : IndepFun (fun x : Sample m n ↦ k (x i) (x j))
      (fun x : Sample m n ↦ g (x r)) P := by
    simpa only [K, Function.comp_def] using hind.comp (measurable_of_finite K) (measurable_of_finite g)
  calc
    _ = ∫ x, k (x i) (x j)*g (x r) ∂P := average_eq_integral_sampleLaw m n hn _
    _ = (∫ x, k (x i) (x j) ∂P)*(∫ x, g (x r) ∂P) :=
      h.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    _ = _ := by
      rw [← average_eq_integral_sampleLaw m n hn (fun x ↦ k (x i) (x j)),
        ← average_eq_integral_sampleLaw m n hn (fun x ↦ g (x r)), average_coordinate m n hn]

private theorem average_mul_sum {ι : Type*} [Fintype ι] {m n : ℕ}
    (f : ι → Sample m n → ℝ) (g : Sample m n → ℝ) :
    average (fun x ↦ (∑ i, f i x)*g x) = ∑ i, average (fun x ↦ f i x*g x) := by
  simp_rw [Finset.sum_mul]
  exact average_finset_sum Finset.univ (fun i x ↦ f i x*g x)

private theorem sum_excluding_index {m : ℕ} (r : Fin m) (c : ℝ) :
    (∑ i : Fin m, if i = r then 0 else c) = ((m:ℝ)-1)*c := by
  have h (i : Fin m) : (if i = r then 0 else c) = c-(if i = r then c else 0) := by
    by_cases hi : i = r <;> simp [hi]
  simp_rw [h, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem sum_incident_weights {m : ℕ} (r : Fin m) (a b : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i = j then 0 else if i = r then a else if j = r then b else 0) = ((m:ℝ)-1)*(a+b) := by
  have h (i j : Fin m) :
      (if i = j then 0 else if i = r then a else if j = r then b else 0) =
        (if i = r then if j = r then 0 else a else 0) +
          (if j = r then if i = r then 0 else b else 0) := by
    by_cases hi : i = r
    · subst i
      by_cases hj : j = r
      · subst j; simp
      · simp [hj, Ne.symm hj]
    · by_cases hj : j = r
      · subst j; simp [hi]
      · simp [hi, hj]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j = r then if i = r then 0 else b else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i = r then if j = r then 0 else b else 0 := by
    rw [Finset.sum_comm]
  simp_rw [h, Finset.sum_add_distrib]
  rw [hswap]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_excluding_index,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Exact mixed moment of the count with a centered function of one coordinate. -/
theorem average_count_mul_coordinate (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (r : Fin m) (g : Fin n → ℝ) (hg : coordinateAverage n g = 0) :
    average (fun x : Sample m n ↦ count kind l m n x*g (x r)) =
      ((m:ℝ)-1)*coordinateAverage n (fun a ↦ rowMean kind l n a*g a) := by
  let k := @directedKernel kind l n
  let a := coordinateAverage n (fun x ↦ coordinateAverage n (k x)*g x)
  let b := coordinateAverage n (fun x ↦ coordinateAverage n (fun y ↦ k y x)*g x)
  have hab : a+b = coordinateAverage n (fun x ↦ rowMean kind l n x*g x) := by
    simp only [a, b, rowMean, k, add_mul, coordinateAverage_add]
  unfold count
  simp_rw [average_mul_sum]
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m,
        if i = j then 0 else if i = r then a else if j = r then b else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i = j
      · simp [hij, average]
      · simp only [if_pos hij, if_neg hij]
        by_cases hir : i = r
        · subst i
          change average (fun x : Sample m n ↦ k (x r) (x j)*g (x r)) = _
          rw [if_pos rfl, average_pair_coordinates m n hn r j hij (fun u v ↦ k u v*g u)]
          simp_rw [coordinateAverage_mul_const] <;> rfl
        · rw [if_neg hir]
          by_cases hjr : j = r
          · subst j
            change average (fun x : Sample m n ↦ k (x i) (x r)*g (x r)) = _
            rw [if_pos rfl, average_pair_coordinates m n hn r i (Ne.symm hij) (fun u v ↦ k v u*g u)]
            simp_rw [coordinateAverage_mul_const] <;> rfl
          · rw [if_neg hjr]
            change average (fun x : Sample m n ↦ k (x i) (x j)*g (x r)) = 0
            rw [average_pair_times_disjoint_coordinate m n hn i j r hir hjr k g,
              hg, mul_zero]
    _ = _ := by rw [sum_incident_weights, hab]

private theorem average_coordinate_mul_coordinate {m n : ℕ} (hn : 0 < n)
    (g : Fin n → ℝ) (hg : coordinateAverage n g = 0) (i j : Fin m) (hij : i ≠ j) :
    average (fun x : Sample m n ↦ g (x i)*g (x j)) = 0 := by
  rw [average_pair_coordinates m n hn i j hij (fun a b ↦ g a*g b)]
  simp_rw [coordinateAverage_const_mul, hg, mul_zero]
  simp [coordinateAverage]

private theorem average_weighted_coordinate_sq (m n : ℕ) (hn : 0 < n)
    (g : Fin n → ℝ) (hg : coordinateAverage n g = 0) (c : ℝ) :
    average (fun x : Sample m n ↦ (∑ i : Fin m, c*g (x i))^2) =
      (m:ℝ)*c^2*coordinateAverage n (fun a ↦ g a^2) := by
  simp only [pow_two]
  simp_rw [Finset.sum_mul_sum]
  rw [average_finset_sum]
  simp_rw [average_finset_sum]
  calc
    _ = ∑ i : Fin m, ∑ j : Fin m,
        if i = j then (c*c)*coordinateAverage n (fun a ↦ g a*g a) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have h : average (fun x : Sample m n ↦ c*g (x i)*(c*g (x j))) =
          (c*c)*average (fun x : Sample m n ↦ g (x i)*g (x j)) := by
        calc
          _ = average (fun x : Sample m n ↦ (c*c)*(g (x i)*g (x j))) := by
            congr 1
            funext x
            ring
          _ = _ := average_const_mul _ _
      rw [h]
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, average_coordinate m n hn i (fun a ↦ g a*g a)]
      · rw [if_neg hij, average_coordinate_mul_coordinate hn g hg i j hij, mul_zero]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- First-order projection bound for the actual paper statistic, at every n>0.
The factor m(m-1)^2 comes from the number of ordered pairs meeting a fixed coordinate. -/
theorem variance_ge_rowVariance (kind : PairKind) (l m n : ℕ) (hn : 0 < n) :
    (m:ℝ)*((m:ℝ)-1)^2*rowVariance kind l n ≤ variance kind l m n := by
  let g := centeredRow kind l n
  let c : ℝ := (m:ℝ)-1
  let L : Sample m n → ℝ := fun x ↦ ∑ i : Fin m, c*g (x i)
  have hg : coordinateAverage n g = 0 := centeredRow_mean_zero kind l n hn
  have hL0 : average L = 0 := by
    unfold L
    rw [average_finset_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [average_const_mul, average_coordinate m n hn i g, hg, mul_zero]
  have hL2 : average (fun x ↦ L x^2) = (m:ℝ)*c^2*rowVariance kind l n :=
    average_weighted_coordinate_sq m n hn g hg c
  have hCross : average (fun x ↦ count kind l m n x*L x) = (m:ℝ)*c^2*rowVariance kind l n := by
    unfold L
    simp_rw [Finset.mul_sum]
    rw [average_finset_sum]
    calc
      _ = ∑ i : Fin m, c^2*rowVariance kind l n := by
        apply Finset.sum_congr rfl
        intro i hi
        have h : average (fun x : Sample m n ↦ count kind l m n x*(c*g (x i))) =
            c*average (fun x : Sample m n ↦ count kind l m n x*g (x i)) := by
          calc
            _ = average (fun x : Sample m n ↦ c*(count kind l m n x*g (x i))) := by
              congr 1
              funext x
              ring
            _ = _ := average_const_mul _ _
        rw [h, average_count_mul_coordinate kind l m n hn i g hg]
        change c*(c*coordinateAverage n (fun a ↦ rowMean kind l n a*centeredRow kind l n a)) = _
        rw [centeredRow_moment kind l n hn]
        ring
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have h := projection_variance_le (count kind l m n) L hL0 (hCross.trans hL2.symm)
  rw [hL2] at h
  exact h

/-- A positive, uniform lower bound on the one-coordinate row variance gives
an explicit cubic bound, with the same conditions for semi and unitary counts. -/
theorem cubic_variance_of_row_bound (kind : PairKind) (l m n : ℕ) (hm : 2 ≤ m)
    (hn : 0 < n) (d : ℝ) (hd : 0 ≤ d) (hrow : d ≤ rowVariance kind l n) :
    (d/4)*(m:ℝ)^3 ≤ variance kind l m n := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hsq : ((m:ℝ)/2)^2 ≤ ((m:ℝ)-1)^2 :=
    pow_le_pow_left₀ (div_nonneg hm0 (by norm_num)) (by linarith) 2
  calc
    _ = (m:ℝ)*((m:ℝ)/2)^2*d := by ring
    _ ≤ (m:ℝ)*((m:ℝ)-1)^2*d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hm0) hd
    _ ≤ (m:ℝ)*((m:ℝ)-1)^2*rowVariance kind l n :=
      mul_le_mul_of_nonneg_left hrow (mul_nonneg hm0 (sq_nonneg _))
    _ ≤ _ := variance_ge_rowVariance kind l m n hn

end VarianceLowerBound
end Paper
