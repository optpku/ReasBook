/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.FiniteStein
import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Finset.Prod

/-! A bounded-degree dependency estimate for the quadratic term in the finite
Stein expansion. This uses covariance cancellation of pairs of products. -/

open MeasureTheory ProbabilityTheory Finset

namespace Paper.FiniteStein

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem memLp_of_abs_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) : MemLp f 2 μ := by
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable b
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf x)

private theorem abs_integral_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) : |∫ x, f x ∂μ| ≤ b := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := b)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf x))

private theorem abs_covariance_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, |f x| ≤ b) (hg : ∀ x, |g x| ≤ b) :
    |covariance f g μ| ≤ 2*b^2 := by
  rw [covariance_eq_sub (memLp_of_abs_bound μ hf) (memLp_of_abs_bound μ hg)]
  have hfg : |∫ x, f x * g x ∂μ| ≤ b^2 := by
    apply abs_integral_bound μ
    intro x
    rw [abs_mul, pow_two]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg _) hb
  have hprod : |(∫ x, f x ∂μ)*(∫ x, g x ∂μ)| ≤ b^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_integral_bound μ hf) (abs_integral_bound μ hg) (abs_nonneg _) hb
  simp only [Pi.mul_apply]
  exact (abs_sub _ _).trans (by linarith)

/-- Variance of a finite sum with at most `D` potentially nonzero covariances
in each row and a uniform bound on the summands. -/
theorem variance_bounded_sum {κ : Type*} [DecidableEq κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset κ) (F : κ → Ω → ℝ)
    (R : κ → Finset κ) (D : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ i ∈ S, ∀ x, |F i x| ≤ b) (hR : ∀ i ∈ S, (R i).card ≤ D)
    (hCov : ∀ i ∈ S, ∀ j ∈ S, j ∉ R i → covariance (F i) (F j) μ = 0) :
    ProbabilityTheory.variance (fun x => ∑ i ∈ S, F i x) μ ≤ (S.card : ℝ)*D*(2*b^2) := by
  rw [variance_fun_sum' (fun i hi => memLp_of_abs_bound μ (hF i hi))]
  have hrow (i : κ) (hi : i ∈ S) : (∑ j ∈ S, covariance (F i) (F j) μ) ≤ (D : ℝ)*(2*b^2) := by
    classical
    let T := S.filter (· ∈ R i)
    have he : (∑ j ∈ S, covariance (F i) (F j) μ) = ∑ j ∈ T, covariance (F i) (F j) μ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      exact hCov i hi j hj (fun h => hnot (Finset.mem_filter.mpr ⟨hj,h⟩))
    have hc : T.card ≤ D := (Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)).trans (hR i hi)
    rw [he]
    calc
      _ ≤ ∑ _j ∈ T, 2*b^2 := Finset.sum_le_sum fun j hj =>
        (le_abs_self _).trans (abs_covariance_bound μ hb (hF i hi) (hF j (Finset.mem_filter.mp hj).1))
      _ = (T.card : ℝ)*(2*b^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  calc
    _ ≤ ∑ _i ∈ S, (D : ℝ)*(2*b^2) := Finset.sum_le_sum hrow
    _ = _ := by simp [mul_assoc]

/-- The ordered pairs whose products enter the neighborhood quadratic sum. -/
def productIndices (N : ι → Finset ι) : Finset (ι × ι) :=
  Finset.univ.biUnion fun i => (N i).image fun j => (i,j)

@[simp] theorem mem_productIndices (N : ι → Finset ι) (p : ι × ι) :
    p ∈ productIndices N ↔ p.2 ∈ N p.1 := by
  rcases p with ⟨i,j⟩
  simp [productIndices, Finset.mem_biUnion]

private theorem card_rows (N : ι → Finset ι) (T : Finset ι) (D : ℕ)
    (hN : ∀ i, (N i).card ≤ D) :
    (T.biUnion fun i => (N i).image fun j => (i,j)).card ≤ T.card*D := by
  calc
    _ ≤ ∑ i ∈ T, ((N i).image fun j => (i,j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, D := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hN i)
    _ = _ := by simp

theorem card_productIndices (N : ι → Finset ι) (D : ℕ) (hN : ∀ i, (N i).card ≤ D) :
    (productIndices N).card ≤ Fintype.card ι * D := by
  simpa [productIndices] using card_rows N Finset.univ D hN

private def productNeighbors (N : ι → Finset ι) (p : ι × ι) : Finset (ι × ι) :=
  (productIndices N).filter fun q => q.1 ∈ N p.1 ∪ N p.2 ∨ q.2 ∈ N p.1 ∪ N p.2

private theorem card_productNeighbors (N : ι → Finset ι) (D : ℕ) (hN : ∀ i, (N i).card ≤ D)
    (hSym : ∀ i j, j ∈ N i ↔ i ∈ N j) (p : ι × ι) :
    (productNeighbors N p).card ≤ 4*D^2 := by
  let T := N p.1 ∪ N p.2
  let S := T.biUnion fun i => (N i).image fun j => (i,j)
  have hsub : productNeighbors N p ⊆ S ∪ S.image Prod.swap := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    have hn := (mem_productIndices N q).mp h.1
    rcases h.2 with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q.1,hq,Finset.mem_image.mpr ⟨q.2,hn,Prod.eta _⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨q.swap,Finset.mem_biUnion.mpr ⟨q.2,hq,Finset.mem_image.mpr
          ⟨q.1,(hSym _ _).mp hn, rfl⟩⟩, by simp⟩)
  have hT : T.card ≤ 2*D := (Finset.card_union_le _ _).trans (by
    have h1 := hN p.1
    have h2 := hN p.2
    omega)
  have hS : S.card ≤ (2*D)*D := (card_rows N T D hN).trans (Nat.mul_le_mul_right D hT)
  calc
    _ ≤ (S ∪ S.image Prod.swap).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ ((2*D)*D)+((2*D)*D) := Nat.add_le_add hS (Finset.card_image_le.trans hS)
    _ = _ := by ring

private theorem quadratic_eq_productSum (Y : ι → Ω → ℝ) (N : ι → Finset ι) (x : Ω) :
    quadraticSum Y N x = ∑ p ∈ productIndices N, Y p.1 x * Y p.2 x := by
  classical
  unfold quadraticSum neighborhoodSum productIndices
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hq
    exact hij (congrArg Prod.fst (ea.trans eb.symm))

/-- The quadratic term has a fourth-moment bound using the actual pair-of-pairs
independence condition. The degree count allows all ordered edges and their reversals. -/
theorem quadratic_variance_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (N : ι → Finset ι) (D : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hY : ∀ i x, |Y i x| ≤ b) (hN : ∀ i, (N i).card ≤ D)
    (hSym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hBlocks : ∀ p q : ι × ι,
      q.1 ∉ N p.1 → q.1 ∉ N p.2 → q.2 ∉ N p.1 → q.2 ∉ N p.2 →
      IndepFun (fun x => Y p.1 x*Y p.2 x) (fun x => Y q.1 x*Y q.2 x) μ) :
    ProbabilityTheory.variance (quadraticSum Y N) μ ≤ 8*(Fintype.card ι : ℝ)*D^3*b^4 := by
  have hbnd (p : ι × ι) (x : Ω) : |Y p.1 x*Y p.2 x| ≤ b^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hY _ _) (hY _ _) (abs_nonneg _) hb
  have hc : ∀ p ∈ productIndices N, ∀ q ∈ productIndices N, q ∉ productNeighbors N p →
      covariance (fun x => Y p.1 x*Y p.2 x) (fun x => Y q.1 x*Y q.2 x) μ = 0 := by
    intro p hp q hq hn
    have h1 : q.1 ∉ N p.1 := fun h => hn (Finset.mem_filter.mpr ⟨hq,Or.inl (Finset.mem_union_left _ h)⟩)
    have h2 : q.1 ∉ N p.2 := fun h => hn (Finset.mem_filter.mpr ⟨hq,Or.inl (Finset.mem_union_right _ h)⟩)
    have h3 : q.2 ∉ N p.1 := fun h => hn (Finset.mem_filter.mpr ⟨hq,Or.inr (Finset.mem_union_left _ h)⟩)
    have h4 : q.2 ∉ N p.2 := fun h => hn (Finset.mem_filter.mpr ⟨hq,Or.inr (Finset.mem_union_right _ h)⟩)
    exact (hBlocks p q h1 h2 h3 h4).covariance_eq_zero (memLp_of_abs_bound μ (hbnd p))
      (memLp_of_abs_bound μ (hbnd q))
  have he : quadraticSum Y N = fun x => ∑ p ∈ productIndices N, Y p.1 x*Y p.2 x :=
    funext (quadratic_eq_productSum Y N)
  rw [he]
  calc
    _ ≤ ((productIndices N).card : ℝ) * (↑(4*D^2 : ℕ)) * (2*(b^2)^2) :=
      variance_bounded_sum μ (productIndices N) (fun p x => Y p.1 x*Y p.2 x)
        (productNeighbors N) _ (sq_nonneg b) (fun p _ => hbnd p)
        (fun p _ => card_productNeighbors N D hN hSym p) hc
    _ ≤ ((Fintype.card ι : ℝ)*D) * (↑(4*D^2 : ℕ)) * (2*(b^2)^2) := by
      gcongr
      exact_mod_cast card_productIndices N D hN
    _ = _ := by push_cast; ring

/-- In a normalized centered sum, the mean of the quadratic term is one. -/
theorem integral_quadratic_eq_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (N : ι → Finset ι) (hmean : ∀ i, (∫ x, Y i x ∂μ) = 0)
    (hind : ∀ i, IndepFun (Y i) (outsideSum Y N i) μ)
    (hsecond : (∫ x, total Y x ^ 2 ∂μ) = 1) :
    (∫ x, quadraticSum Y N x ∂μ) = 1 := by
  have he (x : Ω) : quadraticSum Y N x =
      total Y x ^ 2 - ∑ i, Y i x * outsideSum Y N i x := by
    simp_rw [quadraticSum, ← total_sub_outside, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    simp [total, pow_two]
  simp_rw [he]
  rw [integral_sub (integrable_finite μ _) (integrable_finite μ _), hsecond,
    integral_finset_sum _ (fun _ _ => integrable_finite μ _)]
  have hz (i : ι) : (∫ x, Y i x * outsideSum Y N i x ∂μ) = 0 :=
    cancel_outside μ Y N i (f := id) measurable_id (hmean i) (hind i)
  simp [hz]

end Paper.FiniteStein
