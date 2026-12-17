/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundRowGap
import UnitaryCoprimePairs_LiuLu_2026.Paper.CoprimeProgression

/-! Coprime progression pairs supply the uniform separation of row means. -/
namespace Paper
namespace VarianceLowerBound

def positiveEmbedding {K n : ℕ} (v : Fin K → ℕ)
    (hp : ∀ i, 0 < v i) (hn : ∀ i, v i ≤ n) (hi : Function.Injective v) :
    Fin K ↪ Fin n where
  toFun i := ⟨v i-1, by have := hp i; have := hn i; omega⟩
  inj' := by
    intro i j hij
    apply hi
    have h := congrArg Fin.val hij
    change v i-1 = v j-1 at h
    have := hp i
    have := hp j
    omega

theorem positiveEmbedding_value {K n : ℕ} (v : Fin K → ℕ)
    (hp : ∀ i, 0 < v i) (hn : ∀ i, v i ≤ n) (hi : Function.Injective v) (i : Fin K) :
    (positiveEmbedding v hp hn hi i).val+1 = v i := by
  change v i-1+1 = v i
  have := hp i
  omega

noncomputable def rowContribution (kind : PairKind) (l : ℕ) {n : ℕ}
    (a b y : Fin n) : ℝ :=
  directedKernel kind l a y + directedKernel kind l y a -
    (directedKernel kind l b y + directedKernel kind l y b)

/-- Each successful grid point contributes at least two to the total
before division by the number of column values. -/
theorem sum_row_gaps_ge_count (kind : PairKind) (l : ℕ) {K n : ℕ} (hn : 0 < n)
    (a b y : Fin K ↪ Fin n) (good : Finset (Fin K × Fin K))
    (h0 : ∀ i z, 0 ≤ rowContribution kind l (a i) (b i) z)
    (hgood : ∀ p ∈ good, 2 ≤ rowContribution kind l (a p.1) (b p.1) (y p.2)) :
    2*(good.card:ℝ)/(n:ℝ) ≤ ∑ i : Fin K, (rowMean kind l n (a i)-rowMean kind l n (b i)) := by
  let e : (Fin K × Fin K) ↪ (Fin K × Fin n) :=
    ⟨fun p ↦ (p.1,y p.2), fun p q h ↦
      Prod.ext (congrArg (fun z : Fin K × Fin n ↦ z.1) h)
        (y.injective (congrArg (fun z : Fin K × Fin n ↦ z.2) h))⟩
  let D : Fin K × Fin n → ℝ := fun p ↦ rowContribution kind l (a p.1) (b p.1) p.2
  have hs : 2*(good.card:ℝ) ≤ ∑ p, D p := by
    calc
      _ = ∑ p ∈ good, (2:ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ good, D (e p) := Finset.sum_le_sum hgood
      _ = ∑ p ∈ good.map e, D p := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ ↦ h0 p.1 p.2)
  have hrow (i : Fin K) :
      rowMean kind l n (a i)-rowMean kind l n (b i) =
        (∑ z : Fin n, D (i,z))/(n:ℝ) := by
    simp only [rowMean, coordinateAverage, D, rowContribution, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_div, sub_div]
  rw [Fintype.sum_prod_type] at hs
  simp_rw [hrow, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)

theorem cubic_variance_from_progression_rows (kind : PairKind) (l m n K : ℕ)
    (hl : 0 < l) (hm : 2 ≤ m) (hn : 0 < n) (hK : 36 ≤ K)
    (hnK : n ≤ K*(8*l^2))
    (a b y : Fin K ↪ Fin n) (hab : ∀ i j, a i ≠ b j)
    (h0 : ∀ i z, 0 ≤ rowContribution kind l (a i) (b i) z)
    (hgood : ∀ p ∈ CoprimeProgression.goodPairs l K,
      2 ≤ rowContribution kind l (a p.1) (b p.1) (y p.2)) :
    (1/(8*(1152*(l:ℝ)^4)^2))*(m:ℝ)^3 ≤ variance kind l m n := by
  let good := CoprimeProgression.goodPairs l K
  have hcard : (K:ℝ)^2/36 ≤ (good.card:ℝ) := CoprimeProgression.goodPairs_card_ge l K hK
  have hgap := sum_row_gaps_ge_count kind l hn a b y good h0 hgood
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hnKR : (n:ℝ) ≤ (K:ℝ)*(8*(l:ℝ)^2) := by exact_mod_cast hnK
  have hKL : (n:ℝ)/(8*(l:ℝ)^2) ≤ K := (div_le_iff₀ (by positivity)).2 hnKR
  have hsq := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)/(8*(l:ℝ)^2) by positivity) hKL 2
  have hδ : 0 ≤ 1/(1152*(l:ℝ)^4) := by positivity
  have hdelta : (1/(1152*(l:ℝ)^4))*(n:ℝ) ≤ 2*(good.card:ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ hnR).2
    calc
      (1/(1152*(l:ℝ)^4))*(n:ℝ)*(n:ℝ) =
          ((n:ℝ)/(8*(l:ℝ)^2))^2/18 := by
        field_simp [hlR.ne'] <;> ring
      _ ≤ (K:ℝ)^2/18 := div_le_div_of_nonneg_right hsq (by norm_num)
      _ ≤ 2*(good.card:ℝ) := by linarith
  have h := cubic_variance_of_row_gaps kind l m n hm hn a b hab _ hδ (hdelta.trans hgap)
  convert! h using 1 <;> field_simp [hlR.ne'] <;> ring

theorem progression_width {l n : ℕ} (hl : 0 < l) (hn : 144*l^2 ≤ n) :
    let K := n/(4*l^2)
    36 ≤ K ∧ K*(4*l^2) ≤ n ∧ n ≤ K*(8*l^2) := by
  let M := 4*l^2
  let K := n/M
  have hM : 0 < M := by dsimp [M]; positivity
  have h36 : 36 ≤ K := by
    apply (Nat.le_div_iff_mul_le hM).2
    convert! hn using 1 <;> dsimp [M] <;> ring
  refine ⟨h36, Nat.div_mul_le_self n M, ?_⟩
  have h := Nat.mod_add_div n M
  have hm0 := Nat.mod_lt n hM
  have hM_le : M ≤ M*K := Nat.le_mul_of_pos_right _ (by omega)
  change n%M + M*K = n at h
  change n ≤ K*(8*l^2)
  calc
    n ≤ M*K+M := by omega
    _ ≤ M*K+M*K := Nat.add_le_add_left hM_le _
    _ = _ := by dsimp [M]; ring

theorem progression_value_le {l K : ℕ} (hl : 0 < l) (i : Fin K) :
    CoprimeProgression.value l i ≤ 2*l*K := by
  have hi := Nat.mul_le_mul_left (2*l) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at hi
  unfold CoprimeProgression.value
  omega

theorem progression_value_injective {l K : ℕ} (hl : 0 < l) :
    Function.Injective (fun i : Fin K ↦ CoprimeProgression.value l i) := by
  intro i j h
  apply Fin.ext
  unfold CoprimeProgression.value at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hl) (Nat.add_left_cancel h)

end VarianceLowerBound
end Paper
