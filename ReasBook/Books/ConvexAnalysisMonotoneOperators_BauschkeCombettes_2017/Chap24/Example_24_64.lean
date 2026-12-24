/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Lipschitz
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_61
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_60

noncomputable section

/-- The subset sum appearing in formula `(24.125)` for a chosen `k`-element index set. -/
private def coordinate_subset_sum {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) (J : Finset (Fin N)) : ℝ :=
  J.sum fun i ↦ (EuclideanSpace.equiv (Fin N) ℝ x) i

/-- The function `φ` from `(24.125)`: the maximum of the coordinate sums over all `k`-element
subsets of `Fin N`. -/
def sum_k_largest_coordinates {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let subsets : Finset (Finset (Fin N)) := Finset.univ.powersetCard k
  let hsubsets : subsets.Nonempty := by
    have hk' : k ≤ (Finset.univ : Finset (Fin N)).card := by
      simpa using hk
    simpa [subsets] using
      (Finset.powersetCard_nonempty.2 hk' : (Finset.univ.powersetCard k).Nonempty)
  (subsets.image (coordinate_subset_sum x)).max' (hsubsets.image _)

/-- Helper for Example 24.64: every `k`-element coordinate sum is at most the maximum. -/
private theorem sum_le_sum_k_largest_coordinates {N k : ℕ} (hk : k ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) {J : Finset (Fin N)} (hJ : J.card = k) :
    ∑ i ∈ J, x i ≤ sum_k_largest_coordinates k hk x :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (coordinate_subset_sum x)
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ J, hJ⟩))

/-- Helper for Example 24.64: an upper bound of all `k`-element coordinate sums bounds the
maximum. -/
private theorem sum_k_largest_coordinates_le {N k : ℕ} (hk : k ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) {c : ℝ}
    (hc : ∀ J : Finset (Fin N), J.card = k → ∑ i ∈ J, x i ≤ c) :
    sum_k_largest_coordinates k hk x ≤ c := by
  refine Finset.max'_le _ _ _ fun r hr ↦ ?_
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hr
  exact hc J (Finset.mem_powersetCard.1 hJ).2

/-- The coordinate-max model `(24.125)` is invariant under coordinate permutations. -/
theorem sum_k_largest_coordinates_coordinatePermutationInvariant
    {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    CoordinatePermutationInvariant (sum_k_largest_coordinates k hk) := by
  -- Reindexing a coordinate sum of the permuted vector gives a coordinate sum of `x`.
  have hle : ∀ (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
      sum_k_largest_coordinates k hk (permuteCoordVec σ x) ≤ sum_k_largest_coordinates k hk x := by
    intro σ x
    refine sum_k_largest_coordinates_le hk _ fun J hJ ↦ ?_
    have hsum : ∑ i ∈ J, permuteCoordVec σ x i = ∑ i ∈ J.map σ.symm.toEmbedding, x i := by
      rw [Finset.sum_map]
      rfl
    rw [hsum]
    exact sum_le_sum_k_largest_coordinates hk x (by rw [Finset.card_map, hJ])
  intro σ x
  refine le_antisymm (hle σ x) ?_
  have hback : permuteCoordVec σ.symm (permuteCoordVec σ x) = x := by
    ext i
    simp [permuteCoordVec]
  have h := hle σ.symm (permuteCoordVec σ x)
  rwa [hback] at h

/-- Helper for Example 24.64: the coordinate-max model is `√k`-Lipschitz. -/
private theorem abs_sum_k_largest_coordinates_sub_le {N k : ℕ} (hk : k ≤ N)
    (x y : EuclideanSpace ℝ (Fin N)) :
    |sum_k_largest_coordinates k hk x - sum_k_largest_coordinates k hk y| ≤
      Real.sqrt k * ‖x - y‖ := by
  have hle : ∀ x y : EuclideanSpace ℝ (Fin N), sum_k_largest_coordinates k hk x ≤
      sum_k_largest_coordinates k hk y + Real.sqrt k * ‖x - y‖ := by
    intro x y
    refine sum_k_largest_coordinates_le hk x fun J hJ ↦ ?_
    -- Bound the difference of the coordinate sums by the Cauchy--Schwarz inequality.
    have hcs : ∑ i ∈ J, (x i - y i) ≤ Real.sqrt k * ‖x - y‖ := by
      have hsq : (∑ i ∈ J, (x i - y i)) ^ 2 ≤ (k : ℝ) * ‖x - y‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) fun i ↦ x i - y i
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hJ] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun i _ _ ↦
          sq_nonneg (x i - y i)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    rw [Finset.sum_sub_distrib] at hcs
    linarith [sum_le_sum_k_largest_coordinates hk y hJ]
  rw [abs_sub_le_iff]
  constructor
  · linarith [hle x y]
  · have h := hle y x
    rw [norm_sub_rev] at h
    linarith

/-- Helper for Example 24.64: the coordinate-max model belongs to `Γ₀(ℝ^N)`. -/
private theorem sum_k_largest_coordinates_toEReal_mem_gammaZero {N k : ℕ} (hk : k ≤ N) :
    (sum_k_largest_coordinates k hk).toEReal ∈ Γ₀(EuclideanSpace ℝ (Fin N)) := by
  refine ERealFunction.real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _ ?_ ?_
  · refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt k)) fun x y ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact abs_sum_k_largest_coordinates_sub_le hk x y
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ sum_k_largest_coordinates_le hk _ fun J hJ ↦ ?_⟩
    have hsum : ∑ i ∈ J, (a • x + b • y) i = a * ∑ i ∈ J, x i + b * ∑ i ∈ J, y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    rw [hsum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sum_le_sum_k_largest_coordinates hk x hJ) ha)
      (mul_le_mul_of_nonneg_left (sum_le_sum_k_largest_coordinates hk y hJ) hb)

/-- Helper for Example 24.64: for a nonincreasing family, the first `k` entries have the largest sum
among all `k`-element index sets. -/
private theorem sum_le_sum_castLE_of_antitone {n k : ℕ} (hk : k ≤ n) {a : Fin n → ℝ}
    (ha : Antitone a) (J : Finset (Fin n)) (hJ : J.card = k) :
    ∑ j ∈ J, a j ≤ ∑ i : Fin k, a (i.castLE hk) := by
  -- Enumerate `J` increasingly; its `i`th element has index at least `i`.
  have hindex : ∀ (m : ℕ) (hm : m < k), m ≤ (J.orderEmbOfFin hJ ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : J.orderEmbOfFin hJ ⟨m, by omega⟩ < J.orderEmbOfFin hJ ⟨m + 1, hm⟩ :=
        (J.orderEmbOfFin hJ).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
      have h3 : (J.orderEmbOfFin hJ ⟨m, by omega⟩).1 < (J.orderEmbOfFin hJ ⟨m + 1, hm⟩).1 := h2
      omega
  calc
    ∑ j ∈ J, a j = ∑ j ∈ Finset.univ.image (J.orderEmbOfFin hJ), a j := by
      rw [Finset.image_orderEmbOfFin_univ]
    _ = ∑ i : Fin k, a (J.orderEmbOfFin hJ i) :=
      Finset.sum_image fun i _ j _ h ↦ (J.orderEmbOfFin hJ).injective h
    _ ≤ ∑ i : Fin k, a (i.castLE hk) :=
      Finset.sum_le_sum fun i _ ↦ ha (Fin.le_def.2 (hindex i.1 i.2))

/-- The source function `A ↦ ∑_{i=1}^k λᵢ(A)`, represented on the ambient Euclidean model of
real symmetric matrices and extended by `0` off the symmetric locus. -/
def sum_k_largest_eigenvalues {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (x : SquareMatrixSpace N) : ℝ :=
  let A := euclideanToMatrix x
  if hA : A.IsHermitian then
    let hk' : k ≤ Fintype.card (Fin N) := by
      simpa using hk
    Finset.univ.sum fun i : Fin k ↦ hA.eigenvalues₀ (i.castLE hk')
  else
    0

/-- On the symmetric-matrix locus, `sum_k_largest_eigenvalues` is the coordinate-max model
`(24.125)` evaluated at the canonical ordered eigenvalue vector. -/
theorem sum_k_largest_eigenvalues_eq_sum_k_largest_coordinates
    {N : ℕ} (k : ℕ) (hk : k ≤ N) {x : SquareMatrixSpace N}
    (hx : (euclideanToMatrix x).IsHermitian) :
    sum_k_largest_eigenvalues k hk x =
      sum_k_largest_coordinates k hk (symmetricMatrixEigenvalues hx) := by
  have hk' : k ≤ Fintype.card (Fin N) := by rwa [Fintype.card_fin]
  have hleft : sum_k_largest_eigenvalues k hk x =
      ∑ i : Fin k, hx.eigenvalues₀ (i.castLE hk') := by
    unfold sum_k_largest_eigenvalues
    exact dif_pos hx
  -- `eigenvalues` is the reindexing of the ordered list `eigenvalues₀` by a bijection `e`.
  obtain ⟨e, he⟩ : ∃ e : Fin N ≃ Fin (Fintype.card (Fin N)), ∀ i,
      symmetricMatrixEigenvalues hx i = hx.eigenvalues₀ (e i) :=
    ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm, fun i ↦ rfl⟩
  rw [hleft]
  refine le_antisymm ?_ ?_
  · -- The first `k` ordered eigenvalues form one of the coordinate sums.
    have hsum : ∑ i : Fin k, hx.eigenvalues₀ (i.castLE hk') =
        ∑ j ∈ Finset.univ.map ((Fin.castLEEmb hk').trans e.symm.toEmbedding),
          symmetricMatrixEigenvalues hx j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he]
      simp
    rw [hsum]
    exact sum_le_sum_k_largest_coordinates hk _ (by simp)
  · refine sum_k_largest_coordinates_le hk _ fun J hJ ↦ ?_
    have hsum : ∑ i ∈ J, symmetricMatrixEigenvalues hx i =
        ∑ j ∈ J.map e.toEmbedding, hx.eigenvalues₀ j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ he i
    rw [hsum]
    exact sum_le_sum_castLE_of_antitone hk' hx.eigenvalues₀_antitone _
      (by rw [Finset.card_map, hJ])

/-- Example 24.64 (1): for `k ≤ N`, the map
`A ↦ ∑_{i=1}^k λᵢ(A)` is convex on the real symmetric-matrix locus, represented in the ambient
Euclidean matrix model. -/
theorem sum_k_largest_eigenvalues_convexOn
    {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    _root_.ConvexOn ℝ
      (symmetricMatrixLocus N)
      (sum_k_largest_eigenvalues k hk) := by
  have hφ := sum_k_largest_coordinates_toEReal_mem_gammaZero hk
  have hφsymm : CoordinatePermutationInvariant (sum_k_largest_coordinates k hk).toEReal :=
    fun σ x ↦ Subtype.ext (congrArg (fun r : ℝ ↦ (r : EReal))
      (sum_k_largest_coordinates_coordinatePermutationInvariant k hk σ x))
  -- By Corollary 24.61 the spectral pullback of the coordinate-max model is convex.
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero _ hφ.2.nonempty hφsymm hφ
  have hvalue : ∀ x ∈ symmetricMatrixLocus N,
      (properSymmetricMatrixSpectralPullback _ hφ.2.nonempty hφsymm x : EReal) =
        ((sum_k_largest_eigenvalues k hk x : ℝ) : EReal) := by
    intro x hx
    rw [properSymmetricMatrixSpectralPullback_apply,
      symmetricMatrixSpectralPullback_apply_of_isHermitian _ hx,
      sum_k_largest_eigenvalues_eq_sum_k_largest_coordinates k hk hx]
    rfl
  have hdom : ERealFunction.effectiveDomain
      (properSymmetricMatrixSpectralPullback _ hφ.2.nonempty hφsymm) = symmetricMatrixLocus N := by
    ext x
    rw [ERealFunction.mem_effectiveDomain_iff]
    by_cases hx : x ∈ symmetricMatrixLocus N
    · rw [hvalue x hx]
      exact iff_of_true (EReal.coe_lt_top _) hx
    · rw [properSymmetricMatrixSpectralPullback_apply,
        symmetricMatrixSpectralPullback_apply_of_not_isHermitian _ hx]
      exact iff_of_false (lt_irrefl _) hx
  have hconv := hF.2.toReal_convexOn_effectiveDomain
  rw [hdom] at hconv
  refine hconv.congr fun x hx ↦ ?_
  change (properSymmetricMatrixSpectralPullback _ hφ.2.nonempty hφsymm x : EReal).toReal = _
  rw [hvalue x hx, EReal.toReal_coe]

/-- Example 24.64 (2): for `k ≤ N`, the map
`A ↦ ∑_{i=1}^k λᵢ(A)` is Lipschitz continuous with constant `√k` on the real symmetric-matrix
locus, represented in the ambient Euclidean matrix model. -/
theorem sum_k_largest_eigenvalues_lipschitzOnWith
    {N : ℕ} {k : ℕ} (hk : k ≤ N) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt k))
      (sum_k_largest_eigenvalues k hk)
      (symmetricMatrixLocus N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    sum_k_largest_eigenvalues_eq_sum_k_largest_coordinates k hk hx,
    sum_k_largest_eigenvalues_eq_sum_k_largest_coordinates k hk hy]
  -- The ordered eigenvalue map is `1`-Lipschitz.
  have hle := norm_symmetricMatrixEigenvalues_sub_le hx hy
  rw [matrixToEuclidean_euclideanToMatrix, matrixToEuclidean_euclideanToMatrix] at hle
  exact (abs_sum_k_largest_coordinates_sub_le hk _ _).trans
    (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))
