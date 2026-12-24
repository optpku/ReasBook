/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_64
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_58

namespace ERealFunction

noncomputable section

open scoped BigOperators EuclideanRearrangement InnerProductSpace

/-- Specializing the Chapter 24 owner `sum_k_largest_coordinates` to `k = 1` recovers the
maximum coordinate map from Example 24.25. -/
theorem sum_k_largest_coordinates_one_eq_iSup {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    sum_k_largest_coordinates 1 hN x = ⨆ i : Fin N, x i := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- The one-element subsets are the singletons, whose coordinate sums are the coordinates.
  refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_)
    (ciSup_le fun i ↦ Finset.le_max' _ _ ?_)
  · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hJ).2
    change ∑ j ∈ {i}, (EuclideanSpace.equiv (Fin N) ℝ x) j ≤ _
    rw [Finset.sum_singleton]
    exact le_ciSup (f := fun i : Fin N ↦ x i) (Set.finite_range _).bddAbove i
  · refine Finset.mem_image.2 ⟨{i}, Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
    change ∑ j ∈ {i}, (EuclideanSpace.equiv (Fin N) ℝ x) j = x i
    rw [Finset.sum_singleton]
    rfl

/-- The `Set.Ioi (⊥ : EReal)` packaging of the `k = 1` coordinate-sum owner belongs to
`Γ₀(ℝ^N)`. -/
theorem sum_k_largest_coordinates_one_toEReal_mem_gammaZero {N : ℕ} (hN : 1 ≤ N) :
    (sum_k_largest_coordinates 1 hN).toEReal ∈
      Γ₀(EuclideanSpace ℝ (Fin N)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmax : sum_k_largest_coordinates 1 hN = fun x : EuclideanSpace ℝ (Fin N) ↦ ⨆ i, x i :=
    funext fun x ↦ sum_k_largest_coordinates_one_eq_iSup hN x
  -- A finite maximum of coordinates is continuous and convex.
  refine real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _ ?_ ?_
  · rw [hmax]
    have h : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ x i :=
      Continuous.finset_sup'_apply _ fun i _ ↦ by fun_prop
    simpa only [Finset.sup'_univ_eq_ciSup] using h
  · rw [hmax]
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ciSup_le fun i ↦ ?_⟩
    have hx : x i ≤ ⨆ i, x i := le_ciSup (f := fun i : Fin N ↦ x i) (Set.finite_range _).bddAbove i
    have hy : y i ≤ ⨆ i, y i := le_ciSup (f := fun i : Fin N ↦ y i) (Set.finite_range _).bddAbove i
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Helper: the prefix averages from formula `(24.21)`, indexed on `Fin N` so that
`example_24_25_eta ξ i` is the textbook quantity `η_(i+1)`. -/
def example_24_25_eta {N : ℕ} (ξ : Fin N → ℝ) (i : Fin N) : ℝ :=
  (((-1 : ℝ) + Finset.sum (Finset.Iic i) ξ) / (i.1 + 1) : ℝ)

/-- Helper: the ordered stopping test from `(24.22)`. For `i < N - 1` this is the strict
inequality `η_(i+1) > ξ_(i+2)`, while for the final index it is `η_N ≤ ξ_N`. -/
def example_24_25_cutCondition {N : ℕ} (ξ : Fin N → ℝ) (i : Fin N) : Prop :=
  if h : i.1 + 1 < N then
    example_24_25_eta ξ i > ξ ⟨i.1 + 1, h⟩
  else
    example_24_25_eta ξ i ≤ ξ i

/-- Helper: the sorted candidate vector from formula `(24.23)`, with the first `n + 1`
coordinates equal to `η_(n+1)` and the remaining coordinates unchanged. -/
def example_24_25_candidate {N : ℕ} (ξ : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm
    (fun j : Fin N ↦ if j ≤ n then example_24_25_eta ξ n else ξ j)

/-- Evaluating `example_24_25_candidate` exposes the prefix-constant/suffix-original form from
`(24.23)` coordinatewise. -/
@[simp] theorem example_24_25_candidate_apply {N : ℕ} (ξ : Fin N → ℝ)
    (n j : Fin N) :
    example_24_25_candidate ξ n j =
      if j ≤ n then example_24_25_eta ξ n else ξ j := rfl

section CoordinateMax

variable {N : ℕ} (hN : 1 ≤ N)

local notation "coordinateMax" => Function.toEReal (sum_k_largest_coordinates 1 hN)

/-- Helper for Example 24.25: the subgradient inequality for the coordinate maximum is a real
inequality. -/
private theorem mem_subdifferential_coordinateMax_iff (p u : EuclideanSpace ℝ (Fin N)) :
    u ∈ (∂ coordinateMax) p ↔
      ∀ y : EuclideanSpace ℝ (Fin N), ⟪y - p, u⟫_ℝ + ⨆ i, p i ≤ ⨆ i, y i := by
  rw [mem_subdifferential_iff]
  refine forall_congr' fun y ↦ ?_
  change ((⟪y - p, u⟫_ℝ : ℝ) : EReal) + ((sum_k_largest_coordinates 1 hN p : ℝ) : EReal) ≤
    ((sum_k_largest_coordinates 1 hN y : ℝ) : EReal) ↔ _
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, sum_k_largest_coordinates_one_eq_iSup,
    sum_k_largest_coordinates_one_eq_iSup]

/-- The proximal map of the coordinate-max function commutes with coordinate permutations. -/
theorem prox_coordinate_max_eq_permuteCoordVec
    (hcoordinateMax : coordinateMax ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    Prox[coordinateMax, hcoordinateMax] (permuteCoordVec σ x) =
      permuteCoordVec σ (Prox[coordinateMax, hcoordinateMax] x) := by
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := hcoordinateMax) (x := x) (p := Prox[coordinateMax, hcoordinateMax] x)).1 rfl
  generalize Prox[coordinateMax, hcoordinateMax] x = p at hsub ⊢
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := hcoordinateMax) (x := permuteCoordVec σ x) (p := permuteCoordVec σ p)).2 ?_
  rw [mem_subdifferential_coordinateMax_iff] at hsub ⊢
  intro y
  -- A coordinate permutation preserves maxima and inner products.
  have hsup : ∀ z : EuclideanSpace ℝ (Fin N), ⨆ i, permuteCoordVec σ z i = ⨆ i, z i :=
    fun z ↦ Equiv.iSup_comp (g := fun i ↦ z i) σ.symm
  have hy : permuteCoordVec σ (permuteCoordVec σ.symm y) = y := by
    ext i
    simp [permuteCoordVec]
  have hinner : ⟪y - permuteCoordVec σ p, permuteCoordVec σ x - permuteCoordVec σ p⟫_ℝ =
      ⟪permuteCoordVec σ.symm y - p, x - p⟫_ℝ := by
    simp only [PiLp.inner_apply]
    refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
    simp [permuteCoordVec]
  have h := hsub (permuteCoordVec σ.symm y)
  rw [hinner, hsup, ← hsup (permuteCoordVec σ.symm y), hy] at *
  exact h

/-- Example 24.25 (1): let `x↓` be the nonincreasing rearrangement of `x`, let
`η_(i+1) = (-1 + ∑_{k=0}^i ξ_k) / (i + 1)`, and let `n` be the least index in the ordered list
`η₁ > ξ₂, η₂ > ξ₃, ..., η_(N-1) > ξ_N, η_N ≤ ξ_N`. Then
`Prox_f x↓ = [η_n, ..., η_n, ξ_(n+1), ..., ξ_N]^T`. -/
theorem example_24_25_sorted_prox_eq_prefixAverage_block
    (hcoordinateMax : coordinateMax ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N)
    (hn :
      IsLeast {i : Fin N | example_24_25_cutCondition x↓ i} n) :
    Prox[coordinateMax, hcoordinateMax] x↓ = example_24_25_candidate x↓ n := by
  haveI : Nonempty (Fin N) := ⟨n⟩
  have hanti : Antitone fun i : Fin N ↦ x↓ i :=
    antitone_nonincreasingRearrangement ((EuclideanSpace.equiv (Fin N) ℝ) x)
  generalize x↓ = ξ at hn hanti ⊢
  obtain ⟨hcut, hmin⟩ := hn
  -- The prefix average satisfies `∑_{j ≤ n} (ξ_j - η) = 1`.
  have hcard : ((Finset.Iic n).card : ℝ) = (n.1 : ℝ) + 1 := by
    rw [Fin.card_Iic]
    push_cast
    ring
  have hsum : ∑ j ∈ Finset.Iic n, (ξ j - example_24_25_eta ξ n) = 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, example_24_25_eta]
    field_simp
    ring
  -- Minimality of `n` gives `η_n ≤ ξ_n`.
  have hle : example_24_25_eta ξ n ≤ ξ n := by
    have hn1 : (0 : ℝ) < (n.1 : ℝ) + 1 := by positivity
    rw [example_24_25_eta, div_le_iff₀ hn1]
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have hIic : Finset.Iic n = {n} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [hIic, Finset.sum_singleton, h0]
      norm_num
    · -- The previous index fails the stopping test.
      let m : Fin N := ⟨n.1 - 1, by omega⟩
      have hmn : m < n := by
        rw [Fin.lt_def]
        change n.1 - 1 < n.1
        omega
      have hm : ¬example_24_25_cutCondition ξ m := fun h ↦ absurd (hmin h) (not_le.2 hmn)
      have hm1 : m.1 + 1 < N := by
        change n.1 - 1 + 1 < N
        omega
      have hidx : (⟨m.1 + 1, hm1⟩ : Fin N) = n := by
        apply Fin.ext
        change n.1 - 1 + 1 = n.1
        omega
      rw [example_24_25_cutCondition, dif_pos hm1, hidx, gt_iff_lt, not_lt, example_24_25_eta] at hm
      have hmcast : ((m.1 : ℝ) + 1) = (n.1 : ℝ) := by
        have : m.1 + 1 = n.1 := congrArg Fin.val hidx
        exact_mod_cast this
      have hn0 : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast h0
      rw [hmcast, div_le_iff₀ hn0] at hm
      have hIic : Finset.Iic n = insert n (Finset.Iic m) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        change j.1 ≤ n.1 ↔ j.1 = n.1 ∨ j.1 ≤ n.1 - 1
        omega
      rw [hIic, Finset.sum_insert (by simp [hmn])]
      linarith
  have hge : ∀ j : Fin N, n < j → ξ j ≤ example_24_25_eta ξ n := by
    intro j hj
    have hj' : n.1 + 1 ≤ j.1 := hj
    have hn1 : n.1 + 1 < N := lt_of_le_of_lt hj' j.2
    have hcut' : example_24_25_cutCondition ξ n := hcut
    rw [example_24_25_cutCondition, dif_pos hn1] at hcut'
    exact (hanti (show (⟨n.1 + 1, hn1⟩ : Fin N) ≤ j from hj')).trans hcut'.le
  have hsup : ⨆ i, example_24_25_candidate ξ n i = example_24_25_eta ξ n := by
    refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
    · rw [example_24_25_candidate_apply]
      split_ifs with hj
      · exact le_rfl
      · exact hge j (not_le.1 hj)
    · have h := le_ciSup (f := fun i : Fin N ↦ example_24_25_candidate ξ n i)
        (Set.finite_range _).bddAbove n
      simpa using h
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := hcoordinateMax) (x := ξ) (p := example_24_25_candidate ξ n)).2 ?_
  rw [mem_subdifferential_coordinateMax_iff, hsup]
  intro y
  -- The residual is supported on the first block, where it is a convex weight.
  have hinner : ⟪y - example_24_25_candidate ξ n, ξ - example_24_25_candidate ξ n⟫_ℝ =
      ∑ j ∈ Finset.Iic n, (y j - example_24_25_eta ξ n) * (ξ j - example_24_25_eta ξ n) := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic n))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_Iic.1 hj, mul_comm]
    · intro j _ hj
      have hj' : ¬j ≤ n := fun h ↦ hj (Finset.mem_Iic.2 h)
      simp [hj']
  have hbound : ∑ j ∈ Finset.Iic n, (y j - example_24_25_eta ξ n) *
        (ξ j - example_24_25_eta ξ n) ≤
      ∑ j ∈ Finset.Iic n, ((⨆ i, y i) - example_24_25_eta ξ n) *
        (ξ j - example_24_25_eta ξ n) := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ ?_
    · have := le_ciSup (f := fun i : Fin N ↦ y i) (Set.finite_range _).bddAbove j
      linarith
    · have : ξ n ≤ ξ j := hanti (Finset.mem_Iic.1 hj)
      linarith
  rw [← Finset.mul_sum, hsum, mul_one] at hbound
  rw [hinner]
  linarith

/-- Example 24.25 (2): if the permutation matrix `P` is represented by `σ` with
`permuteCoordVec σ x = x↓`, then the unsorted proximal point is obtained by applying `Pᵀ`,
i.e. by the inverse coordinate permutation, to the sorted proximal point. -/
theorem example_24_25_prox_eq_inverse_permute_sorted_prox
    (hcoordinateMax : coordinateMax ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (σ : Equiv.Perm (Fin N))
    (hσ : permuteCoordVec σ x = x↓) :
    Prox[coordinateMax, hcoordinateMax] x =
      permuteCoordVec σ.symm (Prox[coordinateMax, hcoordinateMax] x↓) := by
  have hprox := prox_coordinate_max_eq_permuteCoordVec hN hcoordinateMax σ x
  rw [hσ] at hprox
  ext i
  have hcoord := congrArg (fun y : EuclideanSpace ℝ (Fin N) ↦ y (σ i)) hprox
  simpa [permuteCoordVec] using hcoord.symm

end CoordinateMax

end

end ERealFunction
