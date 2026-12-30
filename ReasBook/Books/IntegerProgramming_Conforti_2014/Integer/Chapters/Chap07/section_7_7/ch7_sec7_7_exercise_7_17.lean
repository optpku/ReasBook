/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1_4.ch5_sec5_1_4_definition_5_1_4_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_theorem_7_9

open scoped BigOperators

-- Declarations for this item will be appended below by the statement pipeline.

section Exercise717

variable {n : ℕ}

/-- Helper for remote integer-programming sorry cleanup
`Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean`: the row whose two blocks
encode the normalized flow-cover slacks. -/
noncomputable def flowCoverGomoryRow
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ) : Fin (n + n) → ℝ :=
  Fin.append
    (fun j ↦ if j ∈ C then (1 / 2 : ℝ) * (min (a j) lam / lam) else 0)
    (fun j ↦ if j ∈ C then (1 / 2 : ℝ) * (1 / lam) else 0)

/-- Helper for remote integer-programming sorry cleanup
`Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean`: the flow-cover inequality is
equivalent to its normalization by the positive cover excess. -/
lemma flowCoverNormalizedSlack_iff
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    (hlam : 0 < flow_cover_excess a b C) :
    flow_cover_value a b C p ≤ b ↔
      1 ≤
        (∑ j ∈ C,
            (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
              (1 - p.1 j)) +
          ∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j) := by
  have hmin_add_max (j : Fin n) :
      min (a j) (flow_cover_excess a b C) +
          max (a j - flow_cover_excess a b C) 0 =
        a j := by
    -- Split at the excess to identify the complementary `min` and `max` terms.
    rcases le_total (a j) (flow_cover_excess a b C) with haj | haj
    · rw [min_eq_left haj, max_eq_right (sub_nonpos.mpr haj)]
      ring
    · rw [min_eq_right haj, max_eq_left (sub_nonneg.mpr haj)]
      ring
  have hflow_sum :
      flow_cover_value a b C p =
        ∑ j ∈ C,
          (p.2 j +
            max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j)) := by
    -- Put both parts of the flow-cover left-hand side under one finite sum.
    rw [flow_cover_value_eq, Finset.sum_add_distrib]
  have hslack_sum :
      (∑ j ∈ C,
          min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
          ∑ j ∈ C, (a j * p.1 j - p.2 j) =
        ∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) * (1 - p.1 j) +
            (a j * p.1 j - p.2 j)) := by
    -- Likewise, collect the two unnormalized slack blocks pointwise.
    rw [Finset.sum_add_distrib]
  have hbalance :
      flow_cover_value a b C p +
          ((∑ j ∈ C,
              min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
            ∑ j ∈ C, (a j * p.1 j - p.2 j)) =
        ∑ j ∈ C, a j := by
    -- At each cover index, the flow term and the two slacks add back to the capacity.
    rw [hflow_sum, hslack_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    calc
      p.2 j + max (a j - flow_cover_excess a b C) 0 * (1 - p.1 j) +
            (min (a j) (flow_cover_excess a b C) * (1 - p.1 j) +
              (a j * p.1 j - p.2 j)) =
          (min (a j) (flow_cover_excess a b C) +
              max (a j - flow_cover_excess a b C) 0) +
            (a j -
                (min (a j) (flow_cover_excess a b C) +
                  max (a j - flow_cover_excess a b C) 0)) * p.1 j := by
        ring
      _ = a j := by rw [hmin_add_max j]; ring
  have hnormalized_first :
      (∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
            (1 - p.1 j)) =
        (∑ j ∈ C,
            min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) /
          flow_cover_excess a b C := by
    -- Division by the fixed excess commutes with the first finite sum.
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hnormalized_second :
      (∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j)) =
        (∑ j ∈ C, (a j * p.1 j - p.2 j)) / flow_cover_excess a b C := by
    -- The continuous slack block has the same common denominator.
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  have hnormalized :
      (∑ j ∈ C,
          (min (a j) (flow_cover_excess a b C) / flow_cover_excess a b C) *
            (1 - p.1 j)) +
          ∑ j ∈ C, (1 / flow_cover_excess a b C) * (a j * p.1 j - p.2 j) =
        ((∑ j ∈ C,
            min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
          ∑ j ∈ C, (a j * p.1 j - p.2 j)) /
            flow_cover_excess a b C := by
    -- Pull the common reciprocal of the positive excess outside both finite sums.
    rw [hnormalized_first, hnormalized_second, add_div]
  have hflow_iff :
      flow_cover_value a b C p ≤ b ↔
        flow_cover_excess a b C ≤
          (∑ j ∈ C,
              min (a j) (flow_cover_excess a b C) * (1 - p.1 j)) +
            ∑ j ∈ C, (a j * p.1 j - p.2 j) := by
    -- The balance identity and `lambda = sum a - b` move the inequality to total slack.
    have hexcess : flow_cover_excess a b C = (∑ j ∈ C, a j) - b :=
      flow_cover_excess_eq_sum_sub a b C
    constructor <;> intro h <;> linarith [hbalance, hexcess]
  -- Positive division converts the unnormalized lower bound by `lambda` into right-hand side one.
  rw [hflow_iff, hnormalized, le_div_iff₀ hlam]
  ring_nf

/-- Helper for remote integer-programming sorry cleanup
`Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean`: on the integer block, the
explicit row produces the normalized capped-capacity coefficient. -/
lemma flowCoverGomoryCoefficient_castAdd
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (hlam : 0 < lam) (ha_nonneg : ∀ j, 0 ≤ a j)
    (hhalf : 0 < Int.fract (1 / 2 : ℝ)) (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient
        (Finset.univ.image (Fin.castAdd n)) (flowCoverGomoryRow a C lam)
        (1 / 2 : ℝ) hhalf (Fin.castAdd n j) =
      if j ∈ C then min (a j) lam / lam else 0 := by
  have hmem : Fin.castAdd n j ∈ Finset.univ.image (Fin.castAdd n) := by
    simp
  have hfract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    exact Int.fract_eq_self.mpr (by norm_num)
  by_cases hj : j ∈ C
  · have hratio_nonneg : 0 ≤ min (a j) lam / lam :=
      div_nonneg (le_min (ha_nonneg j) hlam.le) hlam.le
    have hratio_le_one : min (a j) lam / lam ≤ 1 :=
      (div_le_one hlam).mpr (min_le_right (a j) lam)
    have halpha_nonneg : 0 ≤ (1 / 2 : ℝ) * (min (a j) lam / lam) :=
      mul_nonneg (by norm_num) hratio_nonneg
    have halpha_lt_one : (1 / 2 : ℝ) * (min (a j) lam / lam) < 1 := by
      nlinarith
    have hfract_alpha :
        Int.fract ((1 / 2 : ℝ) * (min (a j) lam / lam)) =
          (1 / 2 : ℝ) * (min (a j) lam / lam) :=
      Int.fract_eq_self.mpr ⟨halpha_nonneg, halpha_lt_one⟩
    have hbranch :
        Int.fract ((1 / 2 : ℝ) * (min (a j) lam / lam)) ≤
          Int.fract (1 / 2 : ℝ) := by
      rw [hfract_alpha, hfract_half]
      nlinarith
    -- Both fractional parts are explicit, so the first integer coefficient branch cancels `1/2`.
    rw [gomory_mixed_integer_inequality_coefficient_eq, if_pos hmem]
    simp only [flowCoverGomoryRow, Fin.append_left, if_pos hj, hfract_alpha, hfract_half]
    rw [if_pos (by nlinarith [hratio_le_one])]
    ring
  · -- Off the cover the chosen row entry, hence its GMI coefficient, is zero.
    rw [gomory_mixed_integer_inequality_coefficient_eq, if_pos hmem]
    simp only [flowCoverGomoryRow, Fin.append_left, if_neg hj, Int.fract_zero, hfract_half,
      zero_div]
    norm_num

/-- Helper for remote integer-programming sorry cleanup
`Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean`: on the continuous block, the
explicit row produces the reciprocal-excess coefficient. -/
lemma flowCoverGomoryCoefficient_natAdd
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (hlam : 0 < lam) (hhalf : 0 < Int.fract (1 / 2 : ℝ)) (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient
        (Finset.univ.image (Fin.castAdd n)) (flowCoverGomoryRow a C lam)
        (1 / 2 : ℝ) hhalf (Fin.natAdd n j) =
      if j ∈ C then 1 / lam else 0 := by
  have hnotmem : Fin.natAdd n j ∉ Finset.univ.image (Fin.castAdd n) := by
    intro hjmem
    rcases Finset.mem_image.mp hjmem with ⟨i, hi, hij⟩
    have hval := congrArg Fin.val hij
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have hfract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    exact Int.fract_eq_self.mpr (by norm_num)
  by_cases hj : j ∈ C
  · have hrow_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 / lam) :=
      mul_nonneg (by norm_num) (one_div_nonneg.mpr hlam.le)
    -- The second block is continuous and nonnegative, so its coefficient divides by `1/2`.
    rw [gomory_mixed_integer_inequality_coefficient_eq, if_neg hnotmem]
    simp only [flowCoverGomoryRow, Fin.append_right, if_pos hj, if_pos hrow_nonneg, hfract_half]
    ring
  · -- Off the cover the continuous row entry is zero as well.
    rw [gomory_mixed_integer_inequality_coefficient_eq, if_neg hnotmem]
    simp only [flowCoverGomoryRow, Fin.append_right, if_neg hj, zero_div]
    norm_num

/-- Helper for remote integer-programming sorry cleanup
`Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean`: splitting the encoded vector
into its two blocks turns the complete GMI sum into the two normalized slack sums. -/
lemma flowCoverGomoryWeightedSum_eq
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (u v : Fin n → ℝ) (hlam : 0 < lam) (ha_nonneg : ∀ j, 0 ≤ a j)
    (hhalf : 0 < Int.fract (1 / 2 : ℝ)) :
    (∑ i : Fin (n + n),
        gomory_mixed_integer_inequality_coefficient
            (Finset.univ.image (Fin.castAdd n)) (flowCoverGomoryRow a C lam)
            (1 / 2 : ℝ) hhalf i * Fin.append u v i) =
      (∑ j ∈ C, (min (a j) lam / lam) * u j) +
        ∑ j ∈ C, (1 / lam) * v j := by
  classical
  -- Split `Fin (n+n)`, apply the two block formulas, and discard the zero terms off `C`.
  rw [Fin.sum_univ_add]
  simp only [flowCoverGomoryCoefficient_castAdd a C lam hlam ha_nonneg hhalf,
    flowCoverGomoryCoefficient_natAdd a C lam hlam hhalf, Fin.append_left, Fin.append_right,
    ite_mul, zero_mul]
  simp

/-- remote integer-programming sorry cleanup Integer/Chapters/Chap07/section_7_7/ch7_sec7_7_exercise_7_17.lean

Exercise 7.17. Every flow cover inequality `(7.14)` for the single-node flow set can be realized
as a Gomory mixed integer inequality after encoding `(x,y)` as a mixed-integer vector in which the
`x`-coordinates are the integer variables. -/
theorem exercise_7_17_flow_cover_inequality_is_gomory_mixed_integer
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j) (hb_nonneg : 0 ≤ b)
    (hC : IsFlowCover a b C) :
    ∃ α : Fin (n + n) → ℝ, ∃ β : ℝ, ∃ hβ : 0 < Int.fract β,
      ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        flow_cover_value a b C p ≤ b ↔
          Fin.append (fun j ↦ 1 - p.1 j) (fun j ↦ a j * p.1 j - p.2 j) ∈
            gomory_mixed_integer_inequality (Finset.univ.image (Fin.castAdd n)) α β hβ := by
  have hlam : 0 < flow_cover_excess a b C := flow_cover_excess_pos a b C hC
  have hhalf : 0 < Int.fract (1 / 2 : ℝ) := by
    rw [Int.fract_eq_self.mpr (by norm_num)]
    norm_num
  refine ⟨flowCoverGomoryRow a C (flow_cover_excess a b C), (1 / 2 : ℝ), hhalf, ?_⟩
  intro p
  -- Membership reduces to the weighted normalized slack, which is exactly the flow-cover bound.
  rw [mem_gomory_mixed_integer_inequality_iff]
  rw [flowCoverGomoryWeightedSum_eq a C (flow_cover_excess a b C)
    (fun j ↦ 1 - p.1 j) (fun j ↦ a j * p.1 j - p.2 j) hlam ha_nonneg hhalf]
  exact flowCoverNormalizedSlack_iff a b C p hlam

end Exercise717

namespace FlowRow717
noncomputable section
variable {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (M : ℝ)
abbrev Point (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def I (n : ℕ) := Finset.univ.image (fun j : Fin n => (Fin.castAdd n j).succ)

/-- The first variable is the slack on the capacity row restricted to C.
The other two blocks are the complemented binary variables and upper bound slacks. -/
def vars (p : Point n) : Fin (n+n+1) → ℝ :=
  Fin.cons (b - ∑ j ∈ C, p.2 j)
    (Fin.append (fun j => 1 - p.1 j) (fun j => a j * p.1 j - p.2 j))

def row : Fin (n+n+1) → ℝ :=
  Fin.cons (-(1 / M)) (Fin.append (fun j => if j ∈ C then a j / M else 0)
    (fun j => if j ∈ C then 1 / M else 0))

theorem feasible_vars (p : Point n) (hp : p ∈ single_node_flow_set a b) :
    (∀ k, 0 ≤ vars a b C p k) ∧ (∀ k ∈ I n, vars a b C p k = 0 ∨ vars a b C p k = 1) := by
  constructor
  · intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun j _ _ => hp.2.1 j)
      simpa [vars] using sub_nonneg.mpr (h.trans hp.2.2.1)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rcases hp.1 j with h|h <;> simp [vars,h]
      · simpa only [vars,Fin.cons_succ,Fin.append_right] using sub_nonneg.mpr (hp.2.2.2 j)
  · intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    rcases hp.1 j with h|h <;> simp [vars,h]

/-- Aggregation before rounding. The row equality even holds for arbitrary x,y. -/
theorem aggregate (p : Point n) :
    ∑ k, row a C M k * vars a b C p k = flow_cover_excess a b C / M := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [vars,row,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right,ite_mul,zero_mul]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← Finset.sum_add_distrib]
  have h : ∀ j, a j / M * (1 - p.1 j) + 1 / M * (a j * p.1 j - p.2 j) =
      (a j - p.2 j) / M := fun j => by ring
  simp_rw [h]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,flow_cover_excess_eq_sum_sub]
  ring

variable {C a M}
private theorem coefficient {l : ℝ} (hl : 0 < l) (hlM : l < M)
    (ha : ∀ j, 0 ≤ a j) (haM : ∀ j, a j < M)
    (hf : 0 < Int.fract (l/M)) (k : Fin (n+n+1)) :
    (1-l/M) * gomory_mixed_integer_inequality_coefficient (I n) (row a C M) (l/M) hf k +
      row a C M k = (Fin.cons (0 : ℝ)
        (Fin.append (fun j => if j ∈ C then min (a j) l / l else 0)
          (fun j => if j ∈ C then 1 / l else 0)) : Fin (n+n+1) → ℝ) k := by
  have hm := hl.trans hlM
  have H := Int.fract_eq_self.mpr (show l/M ∈ Set.Ico (0:ℝ) 1 from
    ⟨div_nonneg hl.le hm.le,(div_lt_one hm).mpr hlM⟩)
  have h1 : 0 < 1 - l/M := sub_pos.mpr ((div_lt_one hm).mpr hlM)
  rw [gomory_mixed_integer_inequality_coefficient_eq,H]
  refine Fin.cases ?_ (fun i => ?_) k
  · have hi : (0 : Fin (n+n+1)) ∉ I n := by simp [I]
    simp only [if_neg hi,row,Fin.cons_zero,if_neg (show ¬ 0 ≤ -(1/M) by
      exact not_le_of_gt (neg_neg_of_pos (by positivity))),neg_neg]
    rw [mul_div_cancel₀ _ h1.ne']; ring
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hi : (Fin.castAdd n j).succ ∈ I n := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      simp only [if_pos hi,row,Fin.cons_succ,Fin.append_left]
      by_cases hj : j ∈ C
      · have e := Int.fract_eq_self.mpr (show a j/M ∈ Set.Ico (0:ℝ) 1 from
          ⟨div_nonneg (ha j) hm.le,(div_lt_one hm).mpr (haM j)⟩)
        simp only [if_pos hj,e,div_le_div_iff_of_pos_right hm]
        split
        next h => rw [min_eq_left h]; field_simp; ring
        next h =>
          rw [min_eq_right (le_of_not_ge h),mul_div_cancel₀ _ h1.ne',div_self hl.ne']
          ring
      · simp [hj,div_nonneg hl.le hm.le]
    · have hi : (Fin.natAdd n j).succ ∉ I n := by
        intro h
        obtain ⟨r,_,e⟩ := Finset.mem_image.mp h
        have he := congrArg Fin.val e
        simp only [Fin.val_succ,Fin.val_castAdd,Fin.val_natAdd] at he
        omega
      simp only [if_neg hi,row,Fin.cons_succ,Fin.append_right]
      by_cases hj : j ∈ C
      · simp only [if_pos hj,if_pos (show 0 ≤ 1/M by positivity)]
        field_simp
        ring
      · simp [hj]

/-- Eliminating the capacity slack from the actual GMI row leaves the capped
coefficients of (7.14). The identity is (1-f) GMI + raw row = normalized cover. -/
theorem cut (ha : ∀ j, 0 ≤ a j) (hc : IsFlowCover a b C) :
    ∃ M : ℝ, ∃ hf : 0 < Int.fract (flow_cover_excess a b C / M),
      0 < M ∧ ∀ p : Point n,
      (∑ k, row a C M k * vars a b C p k = flow_cover_excess a b C / M) ∧
      (flow_cover_value a b C p ≤ b ↔ vars a b C p ∈
        gomory_mixed_integer_inequality (I n) (row a C M) (flow_cover_excess a b C / M) hf) := by
  let l := flow_cover_excess a b C
  have hl : 0 < l := flow_cover_excess_pos a b C hc
  let m := l + 1 + ∑ j, a j
  have hml : l < m := by unfold m; linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => ha i]
  have hm := hl.trans hml
  have hma (j : Fin n) : a j < m := by
    have hx := Finset.single_le_sum (f := a) (fun i _ => ha i) (Finset.mem_univ j)
    unfold m
    linarith
  have hf : 0 < Int.fract (l/m) := by
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hl.le hm.le,(div_lt_one hm).mpr hml⟩]
    positivity
  refine ⟨m,hf,hm,fun p => ⟨aggregate a b C m p,?_⟩⟩
  rw [flowCoverNormalizedSlack_iff a b C p hl,mem_gomory_mixed_integer_inequality_iff]
  let g := gomory_mixed_integer_inequality_coefficient (I n) (row a C m) (l/m) hf
  have eq : (1-l/m) * (∑ k, g k * vars a b C p k) + l/m =
      (∑ j ∈ C, (min (a j) l / l) * (1 - p.1 j)) +
        ∑ j ∈ C, (1/l) * (a j * p.1 j - p.2 j) := by
    have hr : ∑ k, row a C m k * vars a b C p k = l/m := aggregate a b C m p
    conv_lhs => rhs; rw [← hr]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    unfold g
    simp_rw [← mul_assoc,← add_mul,coefficient (C := C) hl hml ha hma hf]
    rw [Fin.sum_univ_succ,Fin.sum_univ_add]
    simp only [vars,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right]
    simp [ite_mul]
  rw [← eq]
  change _ ↔ 1 ≤ ∑ k, g k * vars a b C p k
  have h := sub_pos.mpr ((div_lt_one hm).mpr hml)
  conv_rhs => rw [← mul_le_mul_iff_right₀ h]
  constructor <;> intro <;> linarith

end
end FlowRow717
