/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Example_3_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Fact_24_67

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius Pointwise

noncomputable section

namespace ERealFunction

/-- The ambient Euclidean coordinate model `ℝ^(M×N)` for real `M × N` matrices. -/
abbrev RectangularMatrixSpace (M N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin M × Fin N)

/-- The Euclidean vectorization of a real `M × N` matrix. -/
abbrev matrixToEuclidean {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    RectangularMatrixSpace M N :=
  (EuclideanSpace.equiv (Fin M × Fin N) ℝ).symm (fun p ↦ A p.1 p.2)

/-- The matrix represented by a vector in `RectangularMatrixSpace M N`. -/
abbrev euclideanToMatrix {M N : ℕ} (x : RectangularMatrixSpace M N) :
    Matrix (Fin M) (Fin N) ℝ :=
  fun i j ↦ (EuclideanSpace.equiv (Fin M × Fin N) ℝ x) (i, j)

@[simp] theorem matrixToEuclidean_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (p : Fin M × Fin N) :
    matrixToEuclidean A p = A p.1 p.2 := by
  simp [matrixToEuclidean]

@[simp] theorem euclideanToMatrix_apply {M N : ℕ} (x : RectangularMatrixSpace M N)
    (i : Fin M) (j : Fin N) :
    euclideanToMatrix x i j = x (i, j) := by
  simp [euclideanToMatrix]

@[simp] theorem euclideanToMatrix_matrixToEuclidean {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) :
    euclideanToMatrix (matrixToEuclidean A) = A := by
  ext i j
  simp

@[simp] theorem matrixToEuclidean_euclideanToMatrix {M N : ℕ}
    (x : RectangularMatrixSpace M N) :
    matrixToEuclidean (euclideanToMatrix x) = x := by
  apply (EuclideanSpace.equiv (Fin M × Fin N) ℝ).injective
  funext p
  simp

/-- Helper for Proposition 24.68: a finite sum of values above `-∞` stays above `-∞`. -/
private theorem finset_sum_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.2 ⟨ha i (Finset.mem_insert_self i s),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)⟩

/-- Helper for Proposition 24.68: the singular-value sum attached to `φ` stays in `]-∞,+∞]`. -/
theorem rectangularMatrixSingularValuePenalty_value_mem_Ioi_bot
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (x : RectangularMatrixSpace M N) :
    (∑ i : Fin (min M N), (φ ((euclideanToMatrix x).singularValues i.1) : EReal)) ∈
      Set.Ioi (⊥ : EReal) :=
  bot_lt_iff_ne_bot.2 (finset_sum_ne_bot _ fun i _ ↦
    (φ ((euclideanToMatrix x).singularValues i.1)).2.ne')

/-- The singular-value penalty `A ↦ ∑ i, φ (σᵢ(A))`, represented on the ambient Euclidean model
`RectangularMatrixSpace M N`. -/
def rectangularMatrixSingularValuePenalty {M N : ℕ}
    (φ : ℝ → Set.Ioi (⊥ : EReal)) :
    RectangularMatrixSpace M N → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    ⟨∑ i : Fin (min M N), (φ ((euclideanToMatrix x).singularValues i.1) : EReal),
      rectangularMatrixSingularValuePenalty_value_mem_Ioi_bot φ x⟩

/-- Evaluating `rectangularMatrixSingularValuePenalty φ` gives the source sum
`∑ i, φ (σᵢ(A))`. -/
@[simp] theorem rectangularMatrixSingularValuePenalty_apply
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (x : RectangularMatrixSpace M N) :
    (rectangularMatrixSingularValuePenalty φ x : EReal) =
      ∑ i : Fin (min M N), (φ ((euclideanToMatrix x).singularValues i.1) : EReal) :=
  rfl

/-- Evaluating `rectangularMatrixSingularValuePenalty φ` at the Euclidean image of a matrix
recovers the source singular-value sum `∑ i, φ (σᵢ(A))`. -/
@[simp] theorem rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (A : Matrix (Fin M) (Fin N) ℝ) :
    (rectangularMatrixSingularValuePenalty φ (matrixToEuclidean A) : EReal) =
      ∑ i : Fin (min M N), (φ (A.singularValues i.1) : EReal) := by
  simpa using
    congrArg
      (fun B : Matrix (Fin M) (Fin N) ℝ ↦
        ∑ i : Fin (min M N), (φ (B.singularValues i.1) : EReal))
      (euclideanToMatrix_matrixToEuclidean A)

/-- The source diagonal matrix `Σ_f`, whose first `A.rank` diagonal entries are
`Prox[φ, hφ] (σᵢ(A))` and whose remaining diagonal entries are `0`. -/
def proxSingularValueDiagonal {M N : ℕ}
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ))
    (A : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  fun i j ↦
    if _ : i.1 = j.1 then
      if _ : i.1 < A.rank then Prox[φ, hφ] (A.singularValues i.1) else 0
    else 0

/-- Evaluating `proxSingularValueDiagonal φ hφ A` unfolds its diagonal-zero definition. -/
@[simp] theorem proxSingularValueDiagonal_apply
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ))
    (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) (j : Fin N) :
    proxSingularValueDiagonal φ hφ A i j =
      if _ : i.1 = j.1 then
        if _ : i.1 < A.rank then Prox[φ, hφ] (A.singularValues i.1) else 0
      else 0 :=
  rfl

/-- The matrix `U * singularValueDiagonal A * Vᵀ` attached to a chosen SVD of `A`. -/
abbrev svdRecomposition {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  ((U : Matrix (Fin M) (Fin M) ℝ) * singularValueDiagonal A) *
    (V : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- The matrix `U * proxSingularValueDiagonal φ hφ A * Vᵀ` from Proposition 24.68. -/
abbrev proxSvdRecomposition {M N : ℕ}
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ))
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  ((U : Matrix (Fin M) (Fin M) ℝ) * proxSingularValueDiagonal φ hφ A) *
    (V : Matrix (Fin N) (Fin N) ℝ)ᵀ

section Helpers

/-- The coercion from `ℝ` to `EReal` commutes with finite sums. -/
theorem coe_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

/-- Helper for Proposition 24.68: finite sums of convergent functions into `EReal` converge, when no
limit is `-∞`. -/
private theorem tendsto_finset_sum_ereal {ι : Type*} (s : Finset ι) {f : ι → ℕ → EReal}
    {a : ι → EReal} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i)))
    (ha : ∀ i ∈ s, a i ≠ ⊥) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hrest := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hcont := EReal.continuousAt_add (p := (a i, ∑ j ∈ s, a j))
      (Or.inr (finset_sum_ne_bot s fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))
      (Or.inl (ha i (Finset.mem_insert_self i s)))
    exact hcont.tendsto.comp (hfi.prodMk_nhds hrest)

private theorem real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [mul_comm]

/-- Helper for Proposition 24.68: the subgradient inequality at a proximal point on the line. -/
private theorem prox_subgradient_real {ψ : ℝ → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(ℝ)) (x : ℝ) :
    ∃ r : ℝ, (ψ (Prox[ψ, hψ] x) : EReal) = (r : EReal) ∧
      ∀ y : ℝ, (((y - Prox[ψ, hψ] x) * (x - Prox[ψ, hψ] x) + r : ℝ) : EReal) ≤ (ψ y : EReal) := by
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := hψ) (x := x) (p := Prox[ψ, hψ] x)).1 rfl
  have hle : ∀ y : ℝ, ((⟪y - Prox[ψ, hψ] x, x - Prox[ψ, hψ] x⟫_ℝ : ℝ) : EReal) +
      (ψ (Prox[ψ, hψ] x) : EReal) ≤ (ψ y : EReal) := (mem_subdifferential_iff _ _ _).1 hsub
  have htop : (ψ (Prox[ψ, hψ] x) : EReal) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := hψ.2.nonempty
    have h := hle y
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact (mem_effectiveDomain_iff.1 hy).ne (top_le_iff.1 h)
  have hr := (EReal.coe_toReal htop (ψ (Prox[ψ, hψ] x)).2.ne').symm
  refine ⟨_, hr, fun y ↦ ?_⟩
  have h := hle y
  rwa [hr, ← EReal.coe_add, real_inner_eq_mul] at h

/-- Helper for Proposition 24.68: on the line, the proximity operator and its residual are both
nondecreasing. -/
private theorem prox_mono_and_residual_mono {ψ : ℝ → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(ℝ))
    {x y : ℝ} (hxy : x ≤ y) :
    Prox[ψ, hψ] x ≤ Prox[ψ, hψ] y ∧ x - Prox[ψ, hψ] x ≤ y - Prox[ψ, hψ] y := by
  obtain ⟨r, hr, hx⟩ := prox_subgradient_real hψ x
  obtain ⟨r', hr', hy⟩ := prox_subgradient_real hψ y
  have h1 := hx (Prox[ψ, hψ] y)
  have h2 := hy (Prox[ψ, hψ] x)
  rw [hr', EReal.coe_le_coe_iff] at h1
  rw [hr, EReal.coe_le_coe_iff] at h2
  generalize Prox[ψ, hψ] x = p at h1 h2 ⊢
  generalize Prox[ψ, hψ] y = q at h1 h2 ⊢
  -- Add the two subgradient inequalities.
  have hmono : (q - p) * ((q - p) - (y - x)) ≤ 0 := by linarith
  constructor
  · by_contra h
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (sub_pos.2 (not_le.1 h)),
      mul_nonneg (sub_pos.2 (not_le.1 h)).le (sub_nonneg.2 hxy)]
  · by_contra h
    have h' : 0 < (q - p) - (y - x) := by linarith [not_le.1 h]
    have hqp : 0 < q - p := by linarith
    exact absurd hmono (not_le.2 (mul_pos hqp h'))

/-- Helper for Proposition 24.68: the proximity operator of an even function fixes `0`. -/
private theorem prox_zero_of_even {ψ : ℝ → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(ℝ))
    (heven : Function.Even ψ) : Prox[ψ, hψ] 0 = 0 := by
  obtain ⟨r, hr, h⟩ := prox_subgradient_real hψ 0
  have hneg := h (-Prox[ψ, hψ] 0)
  rw [heven, hr, EReal.coe_le_coe_iff] at hneg
  have hsq : Prox[ψ, hψ] 0 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (pow_eq_zero_iff two_ne_zero).1 hsq

/-- Helper for Proposition 24.68: the conjugate is bounded by the value of an affine minorant. -/
private theorem gammaZeroConjugate_le_of_affine_minorant {φ : ℝ → Set.Ioi (⊥ : EReal)}
    (hφ : φ ∈ Γ₀(ℝ)) {p t r : ℝ}
    (h : ∀ y : ℝ, (((y - p) * t + r : ℝ) : EReal) ≤ (φ y : EReal)) :
    (φ∗[hφ] t : EReal) ≤ ((p * t - r : ℝ) : EReal) := by
  rw [gammaZeroConjugate_apply, conjugate_apply]
  refine iSup_le fun y ↦ (EReal.sub_le_sub le_rfl (h y)).trans ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_eq_mul]
  linarith

/-- Helper for Proposition 24.68: the subgradient inequality at a scaled proximal point. -/
private theorem scaledProx_subgradient_real {φ : ℝ → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(ℝ))
    (γ : PosReal) (x : ℝ) :
    ∃ r : ℝ, (φ (Prox[γ, φ, hφ] x) : EReal) = (r : EReal) ∧
      ∀ y : ℝ, (((y - Prox[γ, φ, hφ] x) * ((γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x)) + r : ℝ) : EReal) ≤
        (φ y : EReal) := by
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := smul_mem_gammaZero φ hφ γ) (x := x) (p := Prox[γ, φ, hφ] x)).1 rfl
  rw [subdifferential_posReal_smul_eq_smul] at hsub
  have hsub' : (γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x) ∈ (∂ φ) (Prox[γ, φ, hφ] x) :=
    (Set.mem_smul_set_iff_inv_smul_mem₀ hγ _ _).1 hsub
  have hle : ∀ y : ℝ, ((⟪y - Prox[γ, φ, hφ] x, (γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x)⟫_ℝ : ℝ) :
      EReal) + (φ (Prox[γ, φ, hφ] x) : EReal) ≤ (φ y : EReal) :=
    (mem_subdifferential_iff _ _ _).1 hsub'
  have htop : (φ (Prox[γ, φ, hφ] x) : EReal) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := hφ.2.nonempty
    have h := hle y
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact (mem_effectiveDomain_iff.1 hy).ne (top_le_iff.1 h)
  have hr := (EReal.coe_toReal htop (φ (Prox[γ, φ, hφ] x)).2.ne').symm
  refine ⟨_, hr, fun y ↦ ?_⟩
  have h := hle y
  rwa [hr, ← EReal.coe_add, real_inner_eq_mul] at h

/-- Helper for Proposition 24.68: the value `φ(p) + (x - p)² / (2 γ)` of the Moreau envelope at `x`,
for `p = Prox_(γ φ) x`. -/
private def envelopeValue (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (γ : PosReal) (x : ℝ) :
    EReal :=
  (φ (Prox[γ, φ, hφ] x) : EReal) + (((x - Prox[γ, φ, hφ] x) ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal)

/-- Helper for Proposition 24.68: the parameters `1 / (n + 1)`. -/
private def approximationParameter (n : ℕ) : PosReal :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

/-- Helper for Proposition 24.68: the envelope values converge to `φ x` as the parameter tends to
`0`. -/
private theorem tendsto_envelopeValue {φ : ℝ → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(ℝ)) (x : ℝ) :
    Filter.Tendsto (fun n ↦ envelopeValue φ hφ (approximationParameter n) x) Filter.atTop
      (nhds (φ x : EReal)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Pick a real number between `a` and `φ x`, and use lower semicontinuity at `x`.
    obtain ⟨a', haa', ha'⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 (hφ.1 x _ ha')
    obtain ⟨r₀, -, haff⟩ := prox_subgradient_real hφ x
    generalize Prox[φ, hφ] x = q at haff
    -- `K` bounds the gap that the quadratic term has to close at distance `δ`.
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |x - q| + |a' - ((x - q) * (x - q) + r₀)| / δ + 1 := ⟨_, rfl⟩
    have hK0 : 0 < K := by
      rw [hK]
      positivity
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.1 hlim).2 (δ / (2 * K)) (by positivity)] with n hn
    refine haa'.trans_le ?_
    obtain ⟨r, hr, -⟩ := scaledProx_subgradient_real hφ (approximationParameter n) x
    have hγ : 0 < ((approximationParameter n : PosReal) : ℝ) := (approximationParameter n).2
    have hγn : ((approximationParameter n : PosReal) : ℝ) < δ / (2 * K) := hn
    rw [envelopeValue]
    generalize ((approximationParameter n : PosReal) : ℝ) = g at hγ hγn ⊢
    generalize Prox[approximationParameter n, φ, hφ] x = p at hr ⊢
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff]
    by_cases hpx : |p - x| < δ
    · have h : ((a' : ℝ) : EReal) < (φ p : EReal) := hnear (by rwa [Real.dist_eq])
      rw [hr, EReal.coe_lt_coe_iff] at h
      have : 0 ≤ (x - p) ^ 2 / (2 * g) := by positivity
      linarith
    · -- Far from `x`, the quadratic term dominates the affine minorant.
      have hD : δ ≤ |p - x| := not_lt.1 hpx
      have h := haff p
      rw [hr, EReal.coe_le_coe_iff] at h
      have hquad : |p - x| * K ≤ (x - p) ^ 2 / (2 * g) := by
        rw [le_div_iff₀ (by positivity), ← neg_sub p x, neg_sq, ← sq_abs (p - x), sq]
        have h1 : 2 * g * K ≤ δ := by
          rw [lt_div_iff₀ (by positivity)] at hγn
          linarith
        have h2 : 2 * g * K ≤ |p - x| := h1.trans hD
        nlinarith [abs_nonneg (p - x)]
      have hlin : -(|p - x| * |x - q|) ≤ (p - x) * (x - q) := by
        rw [← abs_mul]
        exact neg_abs_le _
      have hgap : a' - ((x - q) * (x - q) + r₀) ≤
          |p - x| * (|a' - ((x - q) * (x - q) + r₀)| / δ) := by
        calc
          a' - ((x - q) * (x - q) + r₀) ≤ |a' - ((x - q) * (x - q) + r₀)| := le_abs_self _
          _ = δ * (|a' - ((x - q) * (x - q) + r₀)| / δ) := by field_simp
          _ ≤ |p - x| * (|a' - ((x - q) * (x - q) + r₀)| / δ) :=
            mul_le_mul_of_nonneg_right hD (by positivity)
      rw [hK] at hquad
      have habs := abs_nonneg (p - x)
      nlinarith
  · -- The envelope never exceeds `φ`.
    refine Filter.Eventually.of_forall fun n ↦ lt_of_le_of_lt ?_ hb
    obtain ⟨r, hr, h⟩ := scaledProx_subgradient_real hφ (approximationParameter n) x
    have hγ : 0 < ((approximationParameter n : PosReal) : ℝ) := (approximationParameter n).2
    rw [envelopeValue, hr, ← EReal.coe_add]
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h x)
    generalize ((approximationParameter n : PosReal) : ℝ) = g at hγ ⊢
    generalize Prox[approximationParameter n, φ, hφ] x = p
    have h1 : (x - p) ^ 2 / (2 * g) = (x - p) * (g⁻¹ * (x - p)) / 2 := by field_simp
    have h2 : 0 ≤ (x - p) * (g⁻¹ * (x - p)) := by
      have : (x - p) * (g⁻¹ * (x - p)) = g⁻¹ * (x - p) ^ 2 := by ring
      rw [this]
      positivity
    linarith

variable {M N : ℕ}

/-- Helper for Proposition 24.68: the Euclidean pairing of two matrices is their trace pairing. -/
private theorem inner_matrixToEuclidean (X B : Matrix (Fin M) (Fin N) ℝ) :
    ⟪matrixToEuclidean X, matrixToEuclidean B⟫_ℝ = trace (Xᵀ * B) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Helper for Proposition 24.68: data of a singular value decomposition with common singular
vectors `b` and `c`. A matrix `X` with `X b_j = s_j c_j` has singular values `s`. -/
private theorem singularValues_eq_of_apply {X : Matrix (Fin M) (Fin N) ℝ}
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {c : Fin N → EuclideanSpace ℝ (Fin M)} (hc_orth : ∀ i j : Fin N, i ≠ j → ⟪c i, c j⟫_ℝ = 0)
    {s : ℕ → ℝ} (hs : Antitone s) (hs0 : ∀ i, 0 ≤ s i) (hc : ∀ j : Fin N, s j ≠ 0 → ‖c j‖ = 1)
    (hX : ∀ j : Fin N, X.toEuclideanLin (b j) = s j • c j) {i : ℕ} (hi : i < N) :
    X.singularValues i = s i := by
  rw [Matrix.singularValues_eq_singularValues_toEuclideanLin]
  exact X.toEuclideanLin.singularValues_eq_of_apply_orthonormalBasis finrank_euclideanSpace_fin b
    hc_orth hs hs0 hc hX hi

/-- Helper for Proposition 24.68: the pairing of two matrices with common singular vectors is the
pairing of their diagonal data. -/
private theorem inner_eq_sum_of_apply {X B : Matrix (Fin M) (Fin N) ℝ}
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {c : Fin N → EuclideanSpace ℝ (Fin M)} {s t : ℕ → ℝ}
    (hc : ∀ j : Fin N, s j * t j ≠ 0 → ‖c j‖ = 1) (hsM : ∀ j, M ≤ j → j < N → s j = 0)
    (hX : ∀ j : Fin N, X.toEuclideanLin (b j) = s j • c j)
    (hB : ∀ j : Fin N, B.toEuclideanLin (b j) = t j • c j) :
    ⟪matrixToEuclidean X, matrixToEuclidean B⟫_ℝ = ∑ i : Fin (min M N), s i * t i := by
  rw [inner_matrixToEuclidean, Matrix.trace_transpose_mul_eq_sum_inner_toEuclideanLin,
    X.toEuclideanLin.sum_inner_apply_eq_trace B.toEuclideanLin,
    ← X.toEuclideanLin.sum_inner_apply_eq_trace B.toEuclideanLin b]
  have hterm : ∀ j : Fin N, ⟪X.toEuclideanLin (b j), B.toEuclideanLin (b j)⟫_ℝ = s j * t j := by
    intro j
    rw [hX, hB, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases h : s j * t j = 0
    · rw [← mul_assoc, h, zero_mul]
    · rw [hc j h, one_pow, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_range fun j ↦ s j * t j,
    ← Finset.sum_range fun j ↦ s j * t j]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (min_le_right M N)) fun j hj hj' ↦ ?_).symm
  have h1 := Finset.mem_range.1 hj
  have h2 : M ≤ j := by
    by_contra h
    exact hj' (Finset.mem_range.2 (lt_min (not_le.1 h) h1))
  rw [hsM j h2 h1, zero_mul]

/-- Helper for Proposition 24.68: singular values with index at least the number of rows vanish. -/
private theorem singularValues_eq_zero_of_le (X : Matrix (Fin M) (Fin N) ℝ) {j : ℕ} (hj : M ≤ j) :
    X.singularValues j = 0 :=
  (Matrix.singularValues_eq_zero_iff_rank_le X).2
    ((Matrix.rank_le_height X).trans hj)

/-- Helper for Proposition 24.68: the Fenchel--Young inequality for singular-value penalties, a
consequence of von Neumann's trace inequality. -/
private theorem inner_le_penalty_add_conjugate_penalty {φ : ℝ → Set.Ioi (⊥ : EReal)}
    (hφ : φ ∈ Γ₀(ℝ)) (X B : Matrix (Fin M) (Fin N) ℝ) :
    ((⟪matrixToEuclidean X, matrixToEuclidean B⟫_ℝ : ℝ) : EReal) ≤
      ∑ i : Fin (min M N), (φ (X.singularValues i.1) : EReal) +
        ∑ i : Fin (min M N), (φ∗[hφ] (B.singularValues i.1) : EReal) := by
  have hvn := (le_abs_self _).trans (von_neumann_trace_inequality X B)
  rw [Fintype.card_fin, Fintype.card_fin,
    Finset.sum_range fun i ↦ X.singularValues i * B.singularValues i] at hvn
  rw [inner_matrixToEuclidean, ← Finset.sum_add_distrib]
  refine (EReal.coe_le_coe_iff.2 hvn).trans ?_
  rw [coe_finset_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfy := fenchel_young_inequality (isProper_of_mem_gammaZero hφ) (X.singularValues i.1)
    (B.singularValues i.1)
  rwa [real_inner_eq_mul] at hfy

/-- Helper for Proposition 24.68: the singular-value penalty of an even `φ` is dominated by the
conjugate of the penalty of `φ*`. -/
private theorem penalty_le_conjugate_conjugate_penalty {φ : ℝ → Set.Ioi (⊥ : EReal)}
    (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ) (Y : Matrix (Fin M) (Fin N) ℝ) :
    ∑ i : Fin (min M N), (φ (Y.singularValues i.1) : EReal) ≤
      conjugate (rectangularMatrixSingularValuePenalty (M := M) (N := N) (φ∗[hφ])).asEReal
        (matrixToEuclidean Y) := by
  obtain ⟨v, u, hv, hu_orth, -, hu⟩ :=
    Y.toEuclideanLin.exists_singularVectors finrank_euclideanSpace_fin
  rw [← Matrix.singularValues_eq_singularValues_toEuclideanLin] at hv hu
  -- Approximate `φ` by its Moreau envelopes.
  refine le_of_tendsto' (tendsto_finset_sum_ereal Finset.univ
    (fun i _ ↦ tendsto_envelopeValue hφ (Y.singularValues i.1))
    fun i _ ↦ (φ (Y.singularValues i.1)).2.ne') fun n ↦ ?_
  generalize approximationParameter n = γ
  have hγ : 0 < (γ : ℝ) := γ.2
  have hγeven : Function.Even (γ • φ) := fun x ↦ Subtype.ext (by
    rw [posReal_smul_apply, posReal_smul_apply, heven])
  have hzero : Prox[γ, φ, hφ] 0 = 0 := prox_zero_of_even (smul_mem_gammaZero φ hφ γ) hγeven
  have hmono : ∀ {x y : ℝ}, x ≤ y → x - Prox[γ, φ, hφ] x ≤ y - Prox[γ, φ, hφ] y :=
    fun hxy ↦ (prox_mono_and_residual_mono (smul_mem_gammaZero φ hφ γ) hxy).2
  -- The approximate dual data `t` are nonincreasing and nonnegative.
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ i, t i =
      (γ : ℝ)⁻¹ * (Y.singularValues i - Prox[γ, φ, hφ] (Y.singularValues i)) := ⟨_, fun _ ↦ rfl⟩
  have ht_anti : Antitone t := fun i j hij ↦ by
    rw [ht, ht]
    exact mul_le_mul_of_nonneg_left (hmono (Matrix.singularValues_antitone Y hij))
      (inv_nonneg.2 hγ.le)
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ by
    rw [ht]
    have h := hmono (Matrix.singularValues_nonneg Y i)
    rw [hzero, sub_zero] at h
    exact mul_nonneg (inv_nonneg.2 hγ.le) h
  have ht_zero : ∀ i, Y.singularValues i = 0 → t i = 0 := fun i hi ↦ by
    rw [ht, hi, hzero, sub_zero, mul_zero]
  -- Build the matrix `B` with the singular vectors of `Y` and the singular values `t`.
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin M) (Fin N) ℝ, ∀ j : Fin N,
      B.toEuclideanLin (v j) = t j • u j := by
    refine ⟨Matrix.toEuclideanLin.symm (v.toBasis.constr ℝ fun j ↦ t j • u j), fun j ↦ ?_⟩
    rw [LinearEquiv.apply_symm_apply, ← v.coe_toBasis, Module.Basis.constr_basis]
  have hBval : ∀ i : Fin (min M N), B.singularValues i.1 = t i.1 := fun i ↦
    singularValues_eq_of_apply v hu_orth ht_anti ht0
      (fun j hj ↦ hu j fun h ↦ hj (ht_zero j h)) hB (i.2.trans_le (min_le_right M N))
  have hinner := inner_eq_sum_of_apply v (c := u) (s := Y.singularValues) (t := t)
    (fun j hj ↦ hu j (left_ne_zero_of_mul hj)) (fun j hj _ ↦ singularValues_eq_zero_of_le Y hj)
    hv hB
  -- Evaluate the supremum defining the conjugate at `B`.
  rw [conjugate_apply]
  refine le_trans ?_ (le_iSup _ (matrixToEuclidean B))
  rw [real_inner_comm, hinner, Function.asEReal_apply,
    rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply]
  choose r hr hline using fun x : ℝ ↦ scaledProx_subgradient_real hφ γ x
  have hdual : ∑ i : Fin (min M N), (φ∗[hφ] (B.singularValues i.1) : EReal) ≤
      ((∑ i : Fin (min M N), (Prox[γ, φ, hφ] (Y.singularValues i.1) * t i.1 -
        r (Y.singularValues i.1)) : ℝ) : EReal) := by
    rw [coe_finset_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hBval, ht]
    exact gammaZeroConjugate_le_of_affine_minorant hφ (hline (Y.singularValues i.1))
  refine le_trans ?_ (EReal.sub_le_sub le_rfl hdual)
  rw [← EReal.coe_sub, ← Finset.sum_sub_distrib, coe_finset_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [envelopeValue, hr, ← EReal.coe_add, EReal.coe_le_coe_iff, ht]
  generalize Y.singularValues i.1 = x
  have h1 : (x - Prox[γ, φ, hφ] x) ^ 2 / (2 * (γ : ℝ)) =
      (x - Prox[γ, φ, hφ] x) * ((γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x)) / 2 := by field_simp
  have h2 : 0 ≤ (x - Prox[γ, φ, hφ] x) * ((γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x)) := by
    have : (x - Prox[γ, φ, hφ] x) * ((γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x)) =
        (γ : ℝ)⁻¹ * (x - Prox[γ, φ, hφ] x) ^ 2 := by ring
    rw [this]
    positivity
  linarith

/-- Helper for Proposition 24.68: the rectangular diagonal matrix with diagonal entries `s i`. -/
private def rectangularDiagonal (M N : ℕ) (s : ℕ → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  fun i j ↦ if i.1 = j.1 then s i.1 else 0

/-- Helper for Proposition 24.68: orthogonal matrices `U` and `V` provide common singular vectors
for all matrices `U Σ Vᵀ` with rectangular diagonal `Σ`. -/
private theorem exists_common_singularVectors (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    ∃ (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
      (c : Fin N → EuclideanSpace ℝ (Fin M)),
      (∀ i j : Fin N, i ≠ j → ⟪c i, c j⟫_ℝ = 0) ∧ (∀ j : Fin N, j.1 < M → ‖c j‖ = 1) ∧
      ∀ (s : ℕ → ℝ) (j : Fin N),
        ((U : Matrix (Fin M) (Fin M) ℝ) * rectangularDiagonal M N s *
          (V : Matrix (Fin N) (Fin N) ℝ)ᵀ).toEuclideanLin (b j) = s j • c j := by
  have hU : (U : Matrix (Fin M) (Fin M) ℝ)ᵀ * (U : Matrix (Fin M) (Fin M) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).1 U.2
  have hV : (V : Matrix (Fin N) (Fin N) ℝ)ᵀ * (V : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 V.2
  have hcol : ∀ {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ), Qᵀ * Q = 1 → ∀ i j : Fin K,
      ⟪WithLp.toLp 2 (fun k ↦ Q k i), WithLp.toLp 2 (fun k ↦ Q k j)⟫_ℝ =
        if i = j then 1 else 0 := by
    intro K Q hQ i j
    have h := congrFun (congrFun hQ i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  -- The columns of `V` form an orthonormal basis.
  have hVorth : Orthonormal ℝ fun j : Fin N ↦
      (WithLp.toLp 2 (fun k ↦ (V : Matrix (Fin N) (Fin N) ℝ) k j) : EuclideanSpace ℝ (Fin N)) :=
    orthonormal_iff_ite.2 fun i j ↦ hcol _ hV i j
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (ι := Fin N) (by simp)
    (s := Set.univ) (v := fun j ↦ WithLp.toLp 2 (fun k ↦ (V : Matrix (Fin N) (Fin N) ℝ) k j))
    (hVorth.comp _ Subtype.val_injective)
  obtain ⟨c, hc⟩ : ∃ c : Fin N → EuclideanSpace ℝ (Fin M), ∀ j, c j =
      if h : j.1 < M then WithLp.toLp 2 (fun k ↦ (U : Matrix (Fin M) (Fin M) ℝ) k ⟨j.1, h⟩)
      else 0 := ⟨_, fun _ ↦ rfl⟩
  refine ⟨b, c, fun i j hij ↦ ?_, fun j hj ↦ ?_, fun s j ↦ ?_⟩
  · rw [hc, hc]
    split_ifs with hi hj
    · rw [hcol _ hU, if_neg fun h ↦ hij (Fin.ext (Fin.mk.inj_iff.1 h))]
    · exact inner_zero_right _
    · exact inner_zero_left _
    · exact inner_zero_left _
  · have h := hcol _ hU ⟨j.1, hj⟩ ⟨j.1, hj⟩
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    rw [hc, dif_pos hj]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · -- Multiply out: `(U Σ Vᵀ) V = U Σ`.
    rw [hb j (Set.mem_univ j)]
    ext k
    have hmul : ((U : Matrix (Fin M) (Fin M) ℝ) * rectangularDiagonal M N s *
          (V : Matrix (Fin N) (Fin N) ℝ)ᵀ) * (V : Matrix (Fin N) (Fin N) ℝ) =
        (U : Matrix (Fin M) (Fin M) ℝ) * rectangularDiagonal M N s := by
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    have hentry := congrFun (congrFun hmul k) j
    rw [Matrix.toLpLin_toLp]
    change (((U : Matrix (Fin M) (Fin M) ℝ) * rectangularDiagonal M N s *
      (V : Matrix (Fin N) (Fin N) ℝ)ᵀ) * (V : Matrix (Fin N) (Fin N) ℝ)) k j = s j * c j k
    rw [hentry, Matrix.mul_apply, hc]
    simp only [rectangularDiagonal]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨j.1, h⟩ : Fin M)]
      · simp [mul_comm]
      · intro l _ hl
        rw [if_neg fun h' ↦ hl (Fin.ext h'), mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      · simp
      · intro l _
        have hne : ¬l.1 = j.1 := fun h' ↦ h (h' ▸ l.2)
        rw [if_neg hne, mul_zero]

end Helpers

/-- If `φ ∈ Γ₀(ℝ)` is even, then the singular-value penalty
`rectangularMatrixSingularValuePenalty φ` belongs to `Γ₀(RectangularMatrixSpace M N)`, for all sizes
`M` and `N`. -/
theorem rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ) :
    rectangularMatrixSingularValuePenalty φ ∈ Γ₀(RectangularMatrixSpace M N) := by
  -- The penalty is the conjugate of the penalty of `φ*`.
  have hconj : (rectangularMatrixSingularValuePenalty (M := M) (N := N) φ).asEReal =
      conjugate (rectangularMatrixSingularValuePenalty (M := M) (N := N) (φ∗[hφ])).asEReal := by
    funext x
    obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (Fin M) (Fin N) ℝ, matrixToEuclidean Y = x :=
      ⟨euclideanToMatrix x, matrixToEuclidean_euclideanToMatrix x⟩
    rw [Function.asEReal_apply, rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply]
    refine le_antisymm (penalty_le_conjugate_conjugate_penalty hφ heven Y) ?_
    rw [conjugate_apply]
    refine iSup_le fun z ↦ ?_
    obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin M) (Fin N) ℝ, matrixToEuclidean B = z :=
      ⟨euclideanToMatrix z, matrixToEuclidean_euclideanToMatrix z⟩
    rw [Function.asEReal_apply, rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply,
      real_inner_comm]
    exact EReal.sub_le_of_le_add (inner_le_penalty_add_conjugate_penalty hφ Y B)
  -- At the zero matrix the penalty is finite.
  have hzero : (φ 0 : EReal) ≠ ⊤ := by
    obtain ⟨r, hr, -⟩ := prox_subgradient_real hφ 0
    rw [prox_zero_of_even hφ heven] at hr
    rw [hr]
    exact EReal.coe_ne_top r
  have hproper : IsProper
      (conjugate (rectangularMatrixSingularValuePenalty (M := M) (N := N) (φ∗[hφ])).asEReal) := by
    rw [← hconj]
    refine ⟨fun x ↦ (rectangularMatrixSingularValuePenalty φ x).2.ne', matrixToEuclidean 0, ?_⟩
    rw [mem_dom_iff_ne_top, Function.asEReal_apply,
      rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply]
    have hvalues : ∀ i : ℕ, (0 : Matrix (Fin M) (Fin N) ℝ).singularValues i = 0 := fun i ↦
      (Matrix.singularValues_eq_zero_iff_rank_le _).2 (Matrix.rank_zero.trans_le (Nat.zero_le i))
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (φ 0 : EReal) = (r : EReal) :=
      ⟨_, (EReal.coe_toReal hzero (φ 0).2.ne').symm⟩
    simp only [hvalues, hr]
    rw [← coe_finset_sum]
    exact EReal.coe_ne_top _
  have hmem := properIoi_mem_gammaZero_of_mem_gamma hproper (conjugate_mem_gamma _)
  have heq : rectangularMatrixSingularValuePenalty (M := M) (N := N) φ = properIoi _ hproper :=
    funext fun x ↦ Subtype.ext (congrFun hconj x)
  rw [heq]
  exact hmem

/-- The proximity operator of the singular-value penalty of an even `φ ∈ Γ₀(ℝ)`, for all sizes `M`
and `N`: if `A = U * singularValueDiagonal A * Vᵀ` is a chosen singular value decomposition, then
the proximal point at `A` is `U * proxSingularValueDiagonal φ hφ A * Vᵀ`. -/
theorem prox_rectangularMatrixSingularValuePenalty_matrixToEuclidean_of_even
    {M N : ℕ} (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    Prox[rectangularMatrixSingularValuePenalty φ,
      rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even φ hφ heven]
        (matrixToEuclidean A) =
      matrixToEuclidean (proxSvdRecomposition φ hφ A U V) := by
  obtain ⟨b, c, hc_orth, hc, hdiag⟩ := exists_common_singularVectors U V
  have hprox0 := prox_zero_of_even hφ heven
  -- The proximal point `P` and the residual `A - P` share the singular vectors of `A`.
  have hσM : ∀ j, M ≤ j → A.singularValues j = 0 := fun j hj ↦ singularValues_eq_zero_of_le A hj
  have hA : ∀ j : Fin N, A.toEuclideanLin (b j) = A.singularValues j • c j := fun j ↦ by
    conv_lhs => rw [hsvd]
    exact hdiag A.singularValues j
  have hdiagonal : proxSingularValueDiagonal φ hφ A =
      rectangularDiagonal M N fun i ↦ Prox[φ, hφ] (A.singularValues i) := by
    funext i j
    rw [proxSingularValueDiagonal_apply, rectangularDiagonal]
    split_ifs with h1 h2
    · rfl
    · rw [(Matrix.singularValues_eq_zero_iff_rank_le A).2 (not_lt.1 h2), hprox0]
    · rfl
  have hP : ∀ j : Fin N, (proxSvdRecomposition φ hφ A U V).toEuclideanLin (b j) =
      Prox[φ, hφ] (A.singularValues j) • c j := fun j ↦ by
    rw [proxSvdRecomposition, hdiagonal]
    exact hdiag (fun i ↦ Prox[φ, hφ] (A.singularValues i)) j
  generalize proxSvdRecomposition φ hφ A U V = P at hP
  have hD : ∀ j : Fin N, (A - P).toEuclideanLin (b j) =
      (A.singularValues j - Prox[φ, hφ] (A.singularValues j)) • c j := fun j ↦ by
    rw [map_sub, LinearMap.sub_apply, hA, hP, sub_smul]
  have hmono : ∀ {x y : ℝ}, x ≤ y → _ := fun hxy ↦ prox_mono_and_residual_mono hφ hxy
  have hp_anti : Antitone fun i ↦ Prox[φ, hφ] (A.singularValues i) := fun i j hij ↦
    (hmono (Matrix.singularValues_antitone A hij)).1
  have hd_anti : Antitone fun i ↦ A.singularValues i - Prox[φ, hφ] (A.singularValues i) :=
    fun i j hij ↦ (hmono (Matrix.singularValues_antitone A hij)).2
  have hp0 : ∀ i, 0 ≤ Prox[φ, hφ] (A.singularValues i) := fun i ↦ by
    have h := (hmono (Matrix.singularValues_nonneg A i)).1
    rwa [hprox0] at h
  have hd0 : ∀ i, 0 ≤ A.singularValues i - Prox[φ, hφ] (A.singularValues i) := fun i ↦ by
    have h := (hmono (Matrix.singularValues_nonneg A i)).2
    rwa [hprox0, sub_zero] at h
  have hunit : ∀ j : Fin N, A.singularValues j ≠ 0 → ‖c j‖ = 1 := fun j hj ↦
    hc j (not_le.1 fun h ↦ hj (hσM j h))
  have hPval : ∀ i : Fin (min M N), P.singularValues i.1 = Prox[φ, hφ] (A.singularValues i.1) :=
    fun i ↦ singularValues_eq_of_apply b hc_orth hp_anti hp0
      (fun j hj ↦ hunit j fun h ↦ hj (by rw [h, hprox0])) hP (i.2.trans_le (min_le_right M N))
  have hDval : ∀ i : Fin (min M N), (A - P).singularValues i.1 =
      A.singularValues i.1 - Prox[φ, hφ] (A.singularValues i.1) :=
    fun i ↦ singularValues_eq_of_apply b hc_orth hd_anti hd0
      (fun j hj ↦ hunit j fun h ↦ hj (by rw [h, hprox0, sub_zero])) hD
        (i.2.trans_le (min_le_right M N))
  have hinner := inner_eq_sum_of_apply b (c := c)
    (s := fun i ↦ Prox[φ, hφ] (A.singularValues i))
    (t := fun i ↦ A.singularValues i - Prox[φ, hφ] (A.singularValues i))
    (fun j hj ↦ hunit j fun h ↦ hj (by rw [h, hprox0, zero_mul]))
    (fun j hj _ ↦ by rw [hσM j hj, hprox0]) hP hD
  -- Check the subgradient inequality at `P`.
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even φ hφ heven)
    (x := matrixToEuclidean A) (p := matrixToEuclidean P)).2 ?_
  have hsub : matrixToEuclidean A - matrixToEuclidean P = matrixToEuclidean (A - P) := by
    ext q
    simp
  rw [hsub, mem_subdifferential_iff]
  intro z
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (Fin M) (Fin N) ℝ, matrixToEuclidean Y = z :=
    ⟨euclideanToMatrix z, matrixToEuclidean_euclideanToMatrix z⟩
  change ((⟪matrixToEuclidean Y - matrixToEuclidean P, matrixToEuclidean (A - P)⟫_ℝ : ℝ) : EReal) +
    (rectangularMatrixSingularValuePenalty φ (matrixToEuclidean P) : EReal) ≤
      (rectangularMatrixSingularValuePenalty φ (matrixToEuclidean Y) : EReal)
  rw [rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply,
    rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply]
  choose r hr hline using fun x : ℝ ↦ prox_subgradient_real hφ x
  have hPsum : ∑ i : Fin (min M N), (φ (P.singularValues i.1) : EReal) =
      ((∑ i : Fin (min M N), r (A.singularValues i.1) : ℝ) : EReal) := by
    rw [coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hPval, hr]
  have hdual : ∑ i : Fin (min M N), (φ∗[hφ] ((A - P).singularValues i.1) : EReal) ≤
      ((∑ i : Fin (min M N), (Prox[φ, hφ] (A.singularValues i.1) *
        (A.singularValues i.1 - Prox[φ, hφ] (A.singularValues i.1)) -
          r (A.singularValues i.1)) : ℝ) : EReal) := by
    rw [coe_finset_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hDval]
    exact gammaZeroConjugate_le_of_affine_minorant hφ (hline (A.singularValues i.1))
  have hfy := (inner_le_penalty_add_conjugate_penalty hφ Y (A - P)).trans
    (add_le_add le_rfl hdual)
  have hfy' := EReal.sub_le_of_le_add hfy
  rw [Finset.sum_sub_distrib, ← hinner, ← EReal.coe_sub] at hfy'
  rw [hPsum, ← EReal.coe_add, inner_sub_left]
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hfy'
  linarith

/-- If `2 ≤ min M N` and `φ ∈ Γ₀(ℝ)` is even, then the singular-value penalty
`rectangularMatrixSingularValuePenalty φ` belongs to `Γ₀(RectangularMatrixSpace M N)`. -/
theorem rectangularMatrixSingularValuePenalty_mem_gammaZero
    {M N : ℕ} (hm : 2 ≤ min M N)
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ) :
    rectangularMatrixSingularValuePenalty φ ∈ Γ₀(RectangularMatrixSpace M N) := by
  -- The size hypothesis from the source is not needed.
  let _ := hm
  exact rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even φ hφ heven

/-- Proposition 24.68: if `2 ≤ min M N`, if `φ ∈ Γ₀(ℝ)` is even, and if
`A = U * singularValueDiagonal A * Vᵀ` is a chosen singular value decomposition of `A`, then the
matrix represented by the proximity operator of `rectangularMatrixSingularValuePenalty φ` at `A`
is `U * proxSingularValueDiagonal φ hφ A * Vᵀ`. -/
theorem prox_rectangularMatrixSingularValuePenalty_eq_orthogonal_conj_proxSingularValueDiagonal
    {M N : ℕ} (hm : 2 ≤ min M N)
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    euclideanToMatrix
        (Prox[rectangularMatrixSingularValuePenalty φ,
          rectangularMatrixSingularValuePenalty_mem_gammaZero hm φ hφ heven]
          (matrixToEuclidean A)) =
      proxSvdRecomposition φ hφ A U V := by
  have h := prox_rectangularMatrixSingularValuePenalty_matrixToEuclidean_of_even φ hφ heven A U V
    hsvd
  rw [h, euclideanToMatrix_matrixToEuclidean]

/-- The coordinate-model form of Proposition 24.68 is obtained by re-vectorizing the matrix-side
proximal identity. -/
theorem prox_rectangularMatrixSingularValuePenalty_matrixToEuclidean
    {M N : ℕ} (hm : 2 ≤ min M N)
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (heven : Function.Even φ)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    Prox[rectangularMatrixSingularValuePenalty φ,
      rectangularMatrixSingularValuePenalty_mem_gammaZero hm φ hφ heven] (matrixToEuclidean A) =
      matrixToEuclidean (proxSvdRecomposition φ hφ A U V) := by
  simpa using
    congrArg matrixToEuclidean
      (prox_rectangularMatrixSingularValuePenalty_eq_orthogonal_conj_proxSingularValueDiagonal
        hm φ hφ heven A U V hsvd)

end ERealFunction
