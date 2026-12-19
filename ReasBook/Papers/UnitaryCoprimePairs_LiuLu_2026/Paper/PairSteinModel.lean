/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalDependence
import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalProofExtensions
import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceCombinatorics
import UnitaryCoprimePairs_LiuLu_2026.Paper.FiniteStein

/-! Local graph conditions for the actual normalized ordered-pair count. -/

open MeasureTheory ProbabilityTheory Finset

namespace Paper.PairSteinModel

noncomputable def deviation (kind : PairKind) (l m n : ℕ) : ℝ :=
  Real.sqrt (variance kind l m n)

noncomputable def summand (kind : PairKind) (l m n : ℕ) (p : PairIndex m) (x : Sample m n) : ℝ :=
  (indicator kind l x p.val.1 p.val.2 - pairMean kind l m n p.val) / deviation kind l m n

theorem card_index_le (m : ℕ) : Fintype.card (PairIndex m) ≤ m^2 := by
  simpa [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective
    (fun p : PairIndex m => p.val) Subtype.val_injective

theorem card_neighborhood_le {m : ℕ} (p : PairIndex m) : (edgeNeighborhood p).card ≤ 4*m := by
  apply Nat.le_trans _ (LocalProofExtensions.card_pairNeighborhood_le_four_mul m p.val.1 p.val.2)
  apply Finset.card_le_card_of_injOn (fun q : PairIndex m => q.val)
  · intro q hq
    have h := (Finset.mem_filter.mp hq).2
    change q.val ∈ LocalProofExtensions.pairNeighborhood m p.val.1 p.val.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property, ?_⟩
    rcases h with e | e | e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr (Or.inl e.symm))
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inr (Or.inr e.symm))
  · exact Subtype.val_injective.injOn

theorem neighborhood_symm {m : ℕ} (p q : PairIndex m) :
    q ∈ edgeNeighborhood p ↔ p ∈ edgeNeighborhood q := by
  simp only [edgeNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, endpointOverlap]
  constructor <;> rintro (h | h | h | h)
  all_goals first
    | exact Or.inl h.symm
    | exact Or.inr (Or.inl h.symm)
    | exact Or.inr (Or.inr (Or.inl h.symm))
    | exact Or.inr (Or.inr (Or.inr h.symm))

theorem abs_summand_le (kind : PairKind) (l m n : ℕ) (hn : 0 < n) (p : PairIndex m)
    (x : Sample m n) : |summand kind l m n p x| ≤ 1 / deviation kind l m n := by
  unfold summand deviation
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right
    (LocalProofExtensions.abs_centeredIndicator_le_one kind l hn p.val.1 p.val.2 x)
    (Real.sqrt_nonneg _)

theorem summand_mean_zero (kind : PairKind) (l m n : ℕ) (hn : 0 < n) (p : PairIndex m) :
    (∫ x, summand kind l m n p x ∂(sampleLaw m n hn : Measure (Sample m n))) = 0 := by
  rw [← average_eq_integral_sampleLaw]
  change average (fun x => LocalProofExtensions.centeredIndicator kind l p.val.1 p.val.2 x /
    deviation kind l m n) = 0
  simp only [div_eq_mul_inv, LocalProofExtensions.average_mul_const,
    LocalProofExtensions.average_centeredIndicator_eq_zero kind l hn, zero_mul]

theorem sum_summand_eq_normalized (kind : PairKind) (l m n : ℕ) (x : Sample m n) :
    FiniteStein.total (summand kind l m n) x = normalized kind l m n x := by
  unfold FiniteStein.total summand normalized deviation
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [VarianceCombinatorics.count_eq_sum_distinctPairs,
    VarianceCombinatorics.expectation_eq_sum_pairMean]
  have hmem (p : Fin m × Fin m) : p ∈ distinctPairs m ↔ p.1 ≠ p.2 := by simp [distinctPairs]
  have hsum (f : Fin m × Fin m → ℝ) :
      (∑ p ∈ distinctPairs m, f p) = ∑ p : PairIndex m, f p.val :=
    Finset.sum_subtype (distinctPairs m) hmem f
  rw [hsum (fun p => indicator kind l x p.1 p.2), hsum (pairMean kind l m n)]

theorem normalized_second_moment (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (hv : 0 < variance kind l m n) :
    (∫ x, (normalized kind l m n x)^2 ∂(sampleLaw m n hn : Measure (Sample m n))) = 1 := by
  rw [← average_eq_integral_sampleLaw]
  have he (x : Sample m n) : (normalized kind l m n x)^2 =
      (count kind l m n x - expectation kind l m n)^2 * (variance kind l m n)⁻¹ := by
    rw [normalized, div_pow, Real.sq_sqrt hv.le, div_eq_mul_inv]
  simp_rw [he, LocalProofExtensions.average_mul_const]
  change variance kind l m n * (variance kind l m n)⁻¹ = 1
  exact mul_inv_cancel₀ hv.ne'

/-- The normalized summand is independent of the scalar sum outside its neighborhood. -/
theorem independent_outside_sum (kind : PairKind) (l m n : ℕ) (hn : 0 < n) (p : PairIndex m) :
    IndepFun (summand kind l m n p) (FiniteStein.outsideSum (summand kind l m n) edgeNeighborhood p)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  let g (z : {q : PairIndex m // q ∉ edgeNeighborhood p} → ℝ) : ℝ :=
    ∑ q ∈ (edgeNeighborhood p)ᶜ,
      if hq : q ∉ edgeNeighborhood p then z ⟨q,hq⟩ / deviation kind l m n else 0
  have hg : Measurable g := by
    unfold g
    apply Finset.measurable_fun_sum
    intro q _
    by_cases hq : q ∉ edgeNeighborhood p
    · let q' : {q : PairIndex m // q ∉ edgeNeighborhood p} := ⟨q,hq⟩
      have hq' : Measurable (fun z : {q : PairIndex m // q ∉ edgeNeighborhood p} → ℝ => z q') :=
        measurable_pi_apply q'
      simpa only [dif_pos hq] using! hq'.div_const (deviation kind l m n)
    · simp only [dif_neg hq]
      exact measurable_const
  have h := (centered_indicator_independent_of_outside kind l m n hn p).comp
    (measurable_id.div_const (deviation kind l m n)) hg
  have he : (fun x : Sample m n => g (fun q => indicator kind l x q.val.val.1 q.val.val.2 -
      pairMean kind l m n q.val.val)) = FiniteStein.outsideSum (summand kind l m n) edgeNeighborhood p := by
    funext x
    unfold g FiniteStein.outsideSum
    apply Finset.sum_congr rfl
    intro q hq
    simp only [dif_pos (Finset.mem_compl.mp hq), summand]
  simpa only [Function.comp_def, id_eq, he, summand] using! h

private def coords {m : ℕ} (p : PairIndex m) : Finset (Fin m) := {p.val.1,p.val.2}

private theorem overlap_of_shared {m : ℕ} {p q : PairIndex m} {a : Fin m}
    (hp : a ∈ coords p) (hq : a ∈ coords q) : q ∈ edgeNeighborhood p := by
  simp only [coords, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rw [edgeNeighborhood, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (hp.symm.trans hq)
  · exact Or.inr (Or.inl (hp.symm.trans hq))
  · exact Or.inr (Or.inr (Or.inl (hp.symm.trans hq)))
  · exact Or.inr (Or.inr (Or.inr (hp.symm.trans hq)))

private noncomputable def onBlock (kind : PairKind) (l m n : ℕ) (p : PairIndex m)
    (S : Finset (Fin m)) (hp : coords p ⊆ S) (z : S → ℕ) : ℝ :=
  ((if pairGCD kind (z ⟨p.val.1,hp (by simp [coords])⟩)
      (z ⟨p.val.2,hp (by simp [coords])⟩) = l then 1 else 0) - pairMean kind l m n p.val) /
    deviation kind l m n

/-- Two products of normalized indicators are independent when their underlying
coordinate blocks are disjoint. This is the stronger cancellation used by Stein. -/
theorem independent_products (kind : PairKind) (l m n : ℕ) (hn : 0 < n)
    (p q : PairIndex m × PairIndex m)
    (h11 : q.1 ∉ edgeNeighborhood p.1) (h21 : q.1 ∉ edgeNeighborhood p.2)
    (h12 : q.2 ∉ edgeNeighborhood p.1) (h22 : q.2 ∉ edgeNeighborhood p.2) :
    IndepFun (fun x => summand kind l m n p.1 x * summand kind l m n p.2 x)
      (fun x => summand kind l m n q.1 x * summand kind l m n q.2 x)
      (sampleLaw m n hn : Measure (Sample m n)) := by
  let S := coords p.1 ∪ coords p.2
  let T := coords q.1 ∪ coords q.2
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact h11 (overlap_of_shared ha hb)
    · exact h12 (overlap_of_shared ha hb)
    · exact h21 (overlap_of_shared ha hb)
    · exact h22 (overlap_of_shared ha hb)
  have hind := (iIndepFun_sample_values m n hn).indepFun_finset S T hST
    (fun i => measurable_of_finite (fun x : Sample m n => value x i))
  let f (z : S → ℕ) := onBlock kind l m n p.1 S Finset.subset_union_left z *
    onBlock kind l m n p.2 S Finset.subset_union_right z
  let g (z : T → ℕ) := onBlock kind l m n q.1 T Finset.subset_union_left z *
    onBlock kind l m n q.2 T Finset.subset_union_right z
  simpa only [Function.comp_def, f, g, onBlock, summand, indicator] using!
    hind.comp (measurable_of_countable f) (measurable_of_countable g)

end Paper.PairSteinModel
