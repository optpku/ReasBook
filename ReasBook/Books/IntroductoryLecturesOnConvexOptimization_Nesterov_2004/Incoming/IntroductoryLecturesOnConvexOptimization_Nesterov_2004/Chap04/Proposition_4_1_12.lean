/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_10_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_1_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_1_11

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Topology ConstrainedArgmin EuclideanOrthant
open scoped CubicRegularizedDiagonalInvariants

noncomputable section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Proposition 4.1.12 lies in the diagonal cubic-regularized quadratic / boundary-degeneration
domain.

Sampled owner declarations:
* `cubicRegularizedDiagonalPerturbedGradient` in `Proposition_4_1_11`, the source-facing owner of
  the perturbation `g + δ e_k`;
* `cubicRegularizedQuadraticObjective` in `Theorem_4_1_11`, the chapter owner of the primal cubic
  model;
* `cubicRegularizedQuadraticDualDomain_eq_Ioi_of_activeGradientSquare_pos` in
  `Proposition_4_1_9`, the nondegenerate dual-domain owner for `G² > 0`;
* `cubicRegularizedQuadraticDiagonal_primalMinimizer_of_dualMaximizer_of_minimalGradientSquare_pos`
  in `Theorem_4_1_10`, the diagonal owner theorem sending a nondegenerate dual maximizer to the
  corresponding primal minimizer;
* `cubicRegularizedDiagonalResolvent_apply` in `Proposition_4_1_10`, the coordinate bridge for
  the canonical diagonal resolvent point;
* `cubicRegularizedDiagonalResolvent_isMinOn` in `Proposition_4_1_10`, the owner-level minimizer
  theorem for that same resolvent point.

Best owner abstraction:
* source-facing: the explicit boundary limit point in the degenerate case;
* core/canonical: the diagonal resolvent point
  `-((Matrix.diagonal fun i ↦ Hdiag i + lam)⁻¹).mulVec g'`;
* bridge/view: the coordinate formulas identifying that resolvent with the textbook entrywise
  description.

Primitive data:
* `g`, `Hdiag`, `M`, the active index `k`, and the perturbed gradient
  `cubicRegularizedDiagonalPerturbedGradient g k δ`.

Derived API:
* the canonical diagonal resolvent expression above, already supported upstream by the existing
  owner-level minimizer theorems;
* the strict interior fact `-H_min < λ_δ*`, derived upstream from perturbed dual optimality in the
  nondegenerate `G² > 0` regime;
* the source-facing boundary limit point `cubicRegularizedDiagonalBoundaryMinimizer`.

This file therefore keeps the boundary-point owner, records the corrected boundary-feasible
canonical resolvent-branch statement as auxiliary API, and avoids presenting that strengthened
statement as the verbatim textbook proposition when the quoted source context is insufficient. -/

/-- The boundary point obtained by letting the perturbed minimizers approach the degenerate dual
boundary `λ = -H_min` while keeping the `k`-th active coordinate negative. -/
def cubicRegularizedDiagonalBoundaryMinimizer
    (g : E) (Hdiag : Fin n → ℝ) (M : ℝ) (k : Fin n) : E :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦
    if i = k then
      -Real.sqrt
        ((4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    else if i ∈ I*[Hdiag] then
      0
    else
      -g i / (Hdiag i - H_min[Hdiag])

/-- Evaluating `cubicRegularizedDiagonalBoundaryMinimizer` gives the inactive-coordinate formula
`-g^(i) / (H_i - H_min)`, the zero coordinates on `I* \\ {k}`, and the negative square-root value
for the distinguished active coordinate `k`. -/
-- Proof sketch: unfold `cubicRegularizedDiagonalBoundaryMinimizer`.
theorem cubicRegularizedDiagonalBoundaryMinimizer_apply
    (g : E) (Hdiag : Fin n → ℝ) (M : ℝ) (k i : Fin n) :
    cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k i =
      if i = k then
        -Real.sqrt
          ((4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
            Finset.sum
              (Finset.univ.filter fun j : Fin n ↦
                j ∉ I*[Hdiag])
              (fun j ↦
                (g j) ^ (2 : ℕ) /
                  (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
      else if i ∈ I*[Hdiag] then
        0
      else
        -g i / (Hdiag i - H_min[Hdiag]) := by
  simp [cubicRegularizedDiagonalBoundaryMinimizer]

section

variable (g : EuclideanSpace ℝ (Fin n)) (Hdiag : Fin n → ℝ) (M : ℝ) (k : Fin n)

local notation "H" => Matrix.diagonal Hdiag
local notation "Dplus(" g' ")" =>
  cubicRegularizedQuadraticDualDomain g' H M ∩ Set.Ici (0 : ℝ)
local notation "gδ(" δ ")" => (g + EuclideanSpace.single k δ : E)
local notation "Aδ(" lamDelta "," δ ")" => Matrix.diagonal fun i ↦ Hdiag i + lamDelta δ
local notation "hδ(" lamDelta "," δ ")" => WithLp.toLp 2 (-Matrix.mulVec ((Aδ(lamDelta, δ))⁻¹) (gδ(δ)))

/-- Helper for Proposition 4.1.12: an index outside the minimal set `I*` has strictly larger
diagonal entry than `H_min`. -/
lemma inactive_diagonal_gap_pos
    {i : Fin n} (hi : i ∉ I*[Hdiag]) :
    0 < Hdiag i - H_min[Hdiag] := by
  -- Inactivity means `Hdiag i ≠ H_min`, and diagonal minimality gives the opposite inequality.
  have hmin_le : H_min[Hdiag] ≤ Hdiag i :=
    diagonalMinimum_le_entry Hdiag i
  have hne : Hdiag i ≠ H_min[Hdiag] := by
    intro hi_eq
    exact hi ((mem_cubicRegularizedMinimalDiagonalIndices_iff Hdiag i).2 hi_eq)
  have hlt : H_min[Hdiag] < Hdiag i :=
    lt_of_le_of_ne hmin_le (Ne.symm hne)
  exact sub_pos.mpr hlt

/-- Helper for Proposition 4.1.12: every perturbed dual maximizer lies in the strict interior
region `-H_min < λ_δ*`. -/
lemma perturbed_dualMaximizer_gt_boundary
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    -H_min[Hdiag] < lamDelta δ := by
  -- The perturbed active mass is positive, so the nondegenerate dual domain is `(-H_min, ∞)`.
  have hGpos : 0 < G²[gδ(δ);Hdiag] := by
    have he := perturbed_activeGradientSquare_eq_delta_sq g Hdiag hk hGzero δ
    exact lt_of_lt_of_eq (pow_pos hδ 2) he.symm
  have hdom_eq :
      cubicRegularizedQuadraticDualDomain (gδ(δ)) H M = Set.Ioi (-H_min[Hdiag]) :=
    cubicRegularizedQuadraticDualDomain_eq_Ioi_of_activeGradientSquare_pos
      (gδ(δ)) Hdiag M hM hGpos
  have hlam_mem : lamDelta δ ∈ Dplus(gδ(δ)) :=
    scalar_dual_maximizer_mem_Dplus_of_activeGradientSquare_pos
      (gδ(δ)) Hdiag M hM hGpos (hopt_max hδ)
  -- Membership in `Dplus` immediately places the maximizer inside the interior dual domain.
  rw [hdom_eq] at hlam_mem
  exact hlam_mem.1

/-- Helper for Proposition 4.1.12: the distinguished denominator
`H_min + λ_δ*` is strictly positive for every perturbed dual maximizer. -/
lemma perturbed_dualMaximizer_denominator_pos
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    0 < H_min[Hdiag] + lamDelta δ := by
  have hlam : -H_min[Hdiag] < lamDelta δ :=
    perturbed_dualMaximizer_gt_boundary
      g Hdiag M k lamDelta hM hk hGzero hopt_max hδ
  -- Rearranging the strict boundary inequality gives the denominator positivity.
  linarith

/-- Helper for Proposition 4.1.12: the distinguished perturbed resolvent coordinate is the
explicit negative fraction `-δ / (H_min + λ_δ*)`. -/
lemma distinguished_coordinate_eq_neg_div
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    hδ(lamDelta, δ) k = -δ / (H_min[Hdiag] + lamDelta δ) := by
  have hn : n ≠ 0 := by
    intro hzero
    subst hzero
    exact Fin.elim0 k
  letI : NeZero n := ⟨hn⟩
  have hlam : -H_min[Hdiag] < lamDelta δ :=
    perturbed_dualMaximizer_gt_boundary
      g Hdiag M k lamDelta hM hk hGzero hopt_max hδ
  have hgk_zero : g k = 0 :=
    active_coordinates_vanish_of_zeroMinimalGradientSquare
      g Hdiag hGzero hk
  have hk_min : Hdiag k = H_min[Hdiag] :=
    (mem_cubicRegularizedMinimalDiagonalIndices_iff Hdiag k).mp hk
  -- Evaluate the perturbed resolvent at the distinguished active coordinate and simplify.
  have hcoord :
      hδ(lamDelta, δ) k =
        -((g + EuclideanSpace.single k δ : E) k) / (Hdiag k + lamDelta δ) := by
    simpa using
      (cubicRegularizedDiagonalResolvent_apply
        (g + EuclideanSpace.single k δ : E) Hdiag (lamDelta δ) hlam k)
  rw [hcoord]
  simp [hgk_zero, hk_min]

/-- Helper for Proposition 4.1.12: perturbing the gradient by `δ e_k` changes the cubic objective
only by the linear term `δ * h k`. -/
private lemma perturbedObjective_eq_objective_add_kCoordinate
    (δ : ℝ) (h : E) :
    cubicRegularizedQuadraticObjective (gδ(δ)) H M h =
      cubicRegularizedQuadraticObjective g H M h + δ * h k := by
  -- Expand the objective and isolate the contribution of the single perturbed coordinate.
  rw [cubicRegularizedQuadraticObjective_apply, cubicRegularizedQuadraticObjective_apply,
    WithLp.ofLp_add, add_dotProduct]
  simp [EuclideanSpace.single]
  <;> ring

/-- Helper for Proposition 4.1.12: the normalized scalar gap obtained by rewriting the perturbed
boundary equation in terms of the shifted denominator `s = H_min[Hdiag] + λ`. -/
private def normalizedBoundaryGap
    (s : ℝ) : ℝ :=
  (4 : ℝ) * (s - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ) -
    Finset.sum
      (Finset.univ.filter fun j : Fin n ↦
        j ∉ I*[Hdiag])
      (fun j ↦
        (g j) ^ (2 : ℕ) /
          (Hdiag j - H_min[Hdiag] + s) ^ (2 : ℕ))

/-- Helper for Proposition 4.1.12: evaluating the normalized boundary gap at `s = 0` recovers
the displayed boundary radicand. -/
@[simp] private lemma normalizedBoundaryGap_zero :
    normalizedBoundaryGap g Hdiag M 0 =
      (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
        Finset.sum
          (Finset.univ.filter fun j : Fin n ↦
            j ∉ I*[Hdiag])
          (fun j ↦
            (g j) ^ (2 : ℕ) /
              (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)) := by
  -- The shifted denominator formula specializes to the boundary radicand at `s = 0`.
  simp [normalizedBoundaryGap]

/-- Helper for Proposition 4.1.12: rewriting the perturbed boundary equation in terms of
`s = H_min[Hdiag] + λ_δ*` isolates the scalar factor `normalizedBoundaryGap g Hdiag M s`. -/
private lemma perturbedBoundaryEquation_eq_shiftSq_mulGap
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (2 : ℕ) =
      (H_min[Hdiag] + lamDelta δ) ^ (2 : ℕ) *
        normalizedBoundaryGap g Hdiag M (H_min[Hdiag] + lamDelta δ) := by
  let s : ℝ := H_min[Hdiag] + lamDelta δ
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hs_pos : 0 < s := by
    simpa [s] using
      perturbed_dualMaximizer_denominator_pos
        (g := g) (Hdiag := Hdiag) (M := M) (k := k)
        lamDelta hM hk hGzero hopt_max hδ
  have hboundary :
      δ ^ (2 : ℕ) / s ^ (2 : ℕ) +
          Finset.sum
            (Finset.univ.filter fun i : Fin n ↦ i ∉ I*[Hdiag])
            (fun i ↦
              (g i) ^ (2 : ℕ) /
                (Hdiag i - H_min[Hdiag] + s) ^ (2 : ℕ)) =
        (4 : ℝ) * (s - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ) := by
    have h := perturbedDiagonalDualMaximizer_satisfies_boundaryEquation g Hdiag M
      hM hδ.ne' hk hGzero (hopt_max hδ)
    simpa only [s, add_sub_cancel_left, ← add_assoc, sub_add_cancel,
      cubicRegularizedDiagonalPerturbedGradient] using h
  have hratio :
      δ ^ (2 : ℕ) / s ^ (2 : ℕ) = normalizedBoundaryGap g Hdiag M s := by
    -- After rewriting the denominator by `s = H_min + λ_δ*`, the remaining term is exactly the
    -- normalized boundary gap.
    dsimp [normalizedBoundaryGap, s] at *
    linarith
  have hs_sq_ne : s ^ (2 : ℕ) ≠ 0 :=
    pow_ne_zero 2 hs_pos.ne'
  have hmain :
      δ ^ (2 : ℕ) =
        normalizedBoundaryGap g Hdiag M s * s ^ (2 : ℕ) :=
    (div_eq_iff hs_sq_ne).mp hratio
  simpa [s, mul_comm] using hmain

/-- Helper for Proposition 4.1.12: every perturbed dual maximizer yields the canonical resolvent
point as a global minimizer of the corresponding perturbed objective. -/
private lemma perturbedResolventIsMinOnOfDualMaximizer
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    IsMinOn
      (cubicRegularizedQuadraticObjective (gδ(δ)) H M)
      Set.univ
      (hδ(lamDelta, δ)) := by
  have hGpos : 0 < G²[gδ(δ);Hdiag] := by
    have he := perturbed_activeGradientSquare_eq_delta_sq g Hdiag hk hGzero δ
    exact lt_of_lt_of_eq (pow_pos hδ 2) he.symm
  have hopt :=
    cubicRegularizedQuadraticDiagonal_primalMinimizer_of_dualMaximizer_of_minimalGradientSquare_pos
      (gδ(δ)) Hdiag M hM hGpos (hopt_max hδ)
  rw [show H + lamDelta δ • (1 : Matrix (Fin n) (Fin n) ℝ) = _ from
    diagonal_shift_eq_diagonal_add_scalar Hdiag (lamDelta δ)] at hopt
  exact hopt

/-- Helper for Proposition 4.1.12: the normalized boundary gap dominates the pure quadratic term
`4 s² / M²` on the nonnegative half-line. -/
private lemma normalizedBoundaryGap_lower_bound_quadratic
    (hM : 0 < M)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible : 0 ≤ normalizedBoundaryGap g Hdiag M 0)
    {s : ℝ} (hs : 0 ≤ s) :
    (4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ) ≤
      normalizedBoundaryGap g Hdiag M s := by
  let inactive : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ j ∉ I*[Hdiag]
  let sumAt : ℝ → ℝ :=
    fun t : ℝ ↦
      Finset.sum inactive
        (fun j ↦
          (g j) ^ (2 : ℕ) /
            (Hdiag j - H_min[Hdiag] + t) ^ (2 : ℕ))
  have hsum_mono : sumAt s ≤ sumAt 0 := by
    -- Each inactive denominator increases with `s`, so each reciprocal-square term decreases.
    refine Finset.sum_le_sum ?_
    intro i hi
    have hi_inactive : i ∉ I*[Hdiag] := by
      simpa [inactive, Finset.mem_filter] using hi
    have hgap_pos :
        0 < Hdiag i - H_min[Hdiag] :=
      inactive_diagonal_gap_pos (Hdiag := Hdiag) hi_inactive
    have hpow_le :
        (Hdiag i - H_min[Hdiag]) ^ (2 : ℕ) ≤
          (Hdiag i - H_min[Hdiag] + s) ^ (2 : ℕ) := by
      nlinarith [hgap_pos, hs]
    have hpow_pos :
        0 < (Hdiag i - H_min[Hdiag]) ^ (2 : ℕ) :=
      pow_pos hgap_pos 2
    have hrecip :
        1 / (Hdiag i - H_min[Hdiag] + s) ^ (2 : ℕ) ≤
          1 / (Hdiag i - H_min[Hdiag]) ^ (2 : ℕ) :=
      one_div_le_one_div_of_le hpow_pos hpow_le
    have hnum_nonneg : 0 ≤ (g i) ^ (2 : ℕ) := by
      positivity
    simpa [sumAt, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hrecip hnum_nonneg
  have hsum0_le :
      sumAt 0 ≤ (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) := by
    -- Boundary feasibility is exactly the nonnegativity of the boundary gap.
    have hgap0 :
        0 ≤
          (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
            sumAt 0 := by
      simpa [normalizedBoundaryGap_zero, sumAt, inactive] using hboundary_feasible
    exact sub_nonneg.mp hgap0
  let c : ℝ := (4 : ℝ) / M ^ (2 : ℕ)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hpoly :
      c * s ^ (2 : ℕ) ≤
        c * ((s - H_min[Hdiag]) ^ (2 : ℕ) - H_min[Hdiag] ^ (2 : ℕ)) := by
    -- The sign assumption `H_min[Hdiag] ≤ 0` gives the quadratic improvement away from zero.
    have hpoly_base :
        s ^ (2 : ℕ) ≤
          (s - H_min[Hdiag]) ^ (2 : ℕ) - H_min[Hdiag] ^ (2 : ℕ) := by
      nlinarith [hHmin_nonpos, hs]
    exact mul_le_mul_of_nonneg_left hpoly_base hc_nonneg
  have hsum_le_first :
      sumAt s ≤ (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) :=
    le_trans hsum_mono hsum0_le
  have hquad :
      (4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ) ≤
        (4 : ℝ) * (s - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ) -
          (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) := by
    simpa [c, div_eq_mul_inv, sub_eq_add_neg, left_distrib, right_distrib, mul_assoc,
      mul_left_comm, mul_comm] using hpoly
  -- Combine the sum monotonicity with the quadratic lower bound on the leading term.
  have hmain :
      (4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ) ≤
        (4 : ℝ) * (s - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ) -
          sumAt s := by
    linarith
  simpa [normalizedBoundaryGap, sumAt, inactive] using hmain

/-- Helper for Proposition 4.1.12: the shifted denominator `H_min[Hdiag] + λ_δ*` satisfies the
uniform bound `sδ² ≤ (M / 2) δ`, hence tends to zero with `δ`. -/
private lemma dualShift_sq_le_linear_of_boundaryEquation
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible : 0 ≤ normalizedBoundaryGap g Hdiag M 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    (H_min[Hdiag] + lamDelta δ) ^ (2 : ℕ) ≤ (M / 2 : ℝ) * δ := by
  let s : ℝ := H_min[Hdiag] + lamDelta δ
  have hs_nonneg : 0 ≤ s := by
    exact le_of_lt <| perturbed_dualMaximizer_denominator_pos
      (g := g) (Hdiag := Hdiag) (M := M) (k := k)
      lamDelta hM hk hGzero hopt_max hδ
  have hgap_lb :
      (4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ) ≤
        normalizedBoundaryGap g Hdiag M s :=
    normalizedBoundaryGap_lower_bound_quadratic
      (g := g) (Hdiag := Hdiag) (M := M) hM hHmin_nonpos hboundary_feasible hs_nonneg
  have hEq :
      δ ^ (2 : ℕ) = s ^ (2 : ℕ) * normalizedBoundaryGap g Hdiag M s := by
    simpa [s] using
      perturbedBoundaryEquation_eq_shiftSq_mulGap
        (g := g) (Hdiag := Hdiag) (M := M) (k := k)
        lamDelta hM hk hGzero hopt_max hδ
  have hquartic :
      s ^ (2 : ℕ) * ((4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ)) ≤
        δ ^ (2 : ℕ) := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hgap_lb (by positivity)
  -- The quartic estimate collapses to the linear bound `s² ≤ (M / 2) δ`.
  have hquartic' := hquartic
  have hM_sq_ne : M ^ (2 : ℕ) ≠ 0 :=
    pow_ne_zero 2 hM.ne'
  field_simp [hM_sq_ne] at hquartic'
  dsimp [s] at hquartic' ⊢
  have hs_sq_nonneg : 0 ≤ (H_min[Hdiag] + lamDelta δ) ^ (2 : ℕ) := by
    positivity
  have hright_nonneg : 0 ≤ (M / 2 : ℝ) * δ := by
    positivity
  nlinarith [hquartic', hs_sq_nonneg, hright_nonneg]

/-- Helper for Proposition 4.1.12: the shifted denominator `H_min[Hdiag] + λ_δ*` tends to the
boundary value `0` as `δ → 0+`. -/
private lemma dualShift_tendsto_zero_of_boundaryEquation
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible : 0 ≤ normalizedBoundaryGap g Hdiag M 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    Filter.Tendsto
      (fun δ : ℝ ↦ H_min[Hdiag] + lamDelta δ)
      (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
  let s : ℝ → ℝ := fun δ : ℝ ↦ H_min[Hdiag] + lamDelta δ
  have hs_sq_nonneg :
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ s δ ^ (2 : ℕ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    positivity
  have hs_sq_le :
      ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), s δ ^ (2 : ℕ) ≤ (M / 2 : ℝ) * δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact dualShift_sq_le_linear_of_boundaryEquation
      (g := g) (Hdiag := Hdiag) (M := M) (k := k)
      lamDelta hM hk hGzero hHmin_nonpos hboundary_feasible hopt_max hδ
  have hright :
      Filter.Tendsto (fun δ : ℝ ↦ (M / 2 : ℝ) * δ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- The linear comparison term vanishes with `δ`.
    have hcont :
        ContinuousAt (fun δ : ℝ ↦ (M / 2 : ℝ) * δ) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hs_sq_tendsto :
      Filter.Tendsto (fun δ : ℝ ↦ s δ ^ (2 : ℕ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' hs_sq_nonneg hs_sq_le hright
  have hs_as_sqrt :
      (fun δ : ℝ ↦ s δ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ ↦ Real.sqrt (s δ ^ (2 : ℕ))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hs_nonneg : 0 ≤ s δ := by
      exact le_of_lt <| perturbed_dualMaximizer_denominator_pos
        (g := g) (Hdiag := Hdiag) (M := M) (k := k)
        lamDelta hM hk hGzero hopt_max hδ
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hs_nonneg]
  have hsqrt_tendsto :
      Filter.Tendsto (fun δ : ℝ ↦ Real.sqrt (s δ ^ (2 : ℕ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    -- Route correction: pass through `sδ² → 0` and the continuity of `Real.sqrt` at zero.
    simpa using!
      (Real.continuous_sqrt.continuousAt.tendsto.comp hs_sq_tendsto)
  exact Filter.Tendsto.congr' hs_as_sqrt.symm hsqrt_tendsto

/-- Helper for Proposition 4.1.12: every active coordinate other than the distinguished index
`k` vanishes identically along the perturbed resolvent branch. -/
private lemma perturbedActiveOtherCoordinate_eq_zero
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ)
    {i : Fin n} (hi : i ∈ I*[Hdiag]) (hik : i ≠ k) :
    hδ(lamDelta, δ) i = 0 := by
  have hn : n ≠ 0 := by
    intro hzero
    subst hzero
    exact Fin.elim0 i
  letI : NeZero n := ⟨hn⟩
  have hlam : -H_min[Hdiag] < lamDelta δ :=
    perturbed_dualMaximizer_gt_boundary
      (g := g) (Hdiag := Hdiag) (M := M) (k := k)
      lamDelta hM hk hGzero hopt_max hδ
  have hgi_zero : g i = 0 :=
    active_coordinates_vanish_of_zeroMinimalGradientSquare
      (g := g) (Hdiag := Hdiag) hGzero hi
  have hcoord :
      hδ(lamDelta, δ) i =
        -((gδ(δ)) i) / (Hdiag i + lamDelta δ) := by
    simpa using
      (cubicRegularizedDiagonalResolvent_apply
        (gδ(δ)) Hdiag (lamDelta δ) hlam i)
  -- The perturbation leaves every active coordinate other than `k` equal to zero.
  rw [hcoord]
  simp [hgi_zero, hik]

/-- Helper for Proposition 4.1.12: the distinguished perturbed resolvent coordinate is the
negative square root of the normalized boundary gap. -/
private lemma distinguishedCoordinate_eq_negSqrtBoundaryGap
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible : 0 ≤ normalizedBoundaryGap g Hdiag M 0)
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ))
    {δ : ℝ} (hδ : 0 < δ) :
    hδ(lamDelta, δ) k =
      -Real.sqrt
        (normalizedBoundaryGap g Hdiag M
          (H_min[Hdiag] + lamDelta δ)) := by
  let s : ℝ := H_min[Hdiag] + lamDelta δ
  have hs_pos : 0 < s := by
    simpa [s] using
      perturbed_dualMaximizer_denominator_pos
        (g := g) (Hdiag := Hdiag) (M := M) (k := k)
        lamDelta hM hk hGzero hopt_max hδ
  have hcoord_div :
      hδ(lamDelta, δ) k = -δ / s := by
    simpa [s] using
      distinguished_coordinate_eq_neg_div
        (g := g) (Hdiag := Hdiag) (M := M) (k := k)
        lamDelta hM hk hGzero hopt_max hδ
  have hgap_nonneg :
      0 ≤ normalizedBoundaryGap g Hdiag M s := by
    have hgap_lb :
        (4 : ℝ) * s ^ (2 : ℕ) / M ^ (2 : ℕ) ≤
          normalizedBoundaryGap g Hdiag M s :=
      normalizedBoundaryGap_lower_bound_quadratic
        (g := g) (Hdiag := Hdiag) (M := M)
        hM hHmin_nonpos hboundary_feasible (le_of_lt hs_pos)
    exact le_trans (by positivity) hgap_lb
  have hsq :
      (δ / s) ^ (2 : ℕ) = normalizedBoundaryGap g Hdiag M s := by
    have hEq :
        δ ^ (2 : ℕ) = s ^ (2 : ℕ) * normalizedBoundaryGap g Hdiag M s := by
      simpa [s] using
        perturbedBoundaryEquation_eq_shiftSq_mulGap
          (g := g) (Hdiag := Hdiag) (M := M) (k := k)
          lamDelta hM hk hGzero hopt_max hδ
    have hs_sq_ne : s ^ (2 : ℕ) ≠ 0 :=
      pow_ne_zero 2 hs_pos.ne'
    have hratio :
        δ ^ (2 : ℕ) / s ^ (2 : ℕ) =
          normalizedBoundaryGap g Hdiag M s := by
      exact (div_eq_iff hs_sq_ne).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hEq
    have hpow_div :
        (δ / s) ^ (2 : ℕ) = δ ^ (2 : ℕ) / s ^ (2 : ℕ) := by
      field_simp [pow_two, hs_pos.ne']
    exact hpow_div.trans hratio
  have hdiv_nonneg : 0 ≤ δ / s := by
    exact div_nonneg (le_of_lt hδ) (le_of_lt hs_pos)
  have hdiv_eq_sqrt :
      δ / s = Real.sqrt (normalizedBoundaryGap g Hdiag M s) := by
    -- Nonnegativity selects the positive square root of the normalized gap.
    have hsqrt_eq :
        Real.sqrt ((δ / s) ^ (2 : ℕ)) =
          Real.sqrt (normalizedBoundaryGap g Hdiag M s) := by
      rw [hsq]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hdiv_nonneg] at hsqrt_eq
    exact hsqrt_eq
  have hneg_div : -δ / s = -(δ / s) := by
    ring
  rw [hcoord_div, hneg_div, hdiv_eq_sqrt]

/-- Helper for Proposition 4.1.12: under the repaired boundary-feasibility hypothesis
given by the displayed square-root radicand, `cubicRegularizedDiagonalBoundaryMinimizer` is
indeed defined using a real square root. -/
theorem cubicRegularizedDiagonalBoundaryMinimizer_radicand_nonneg
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible :
      0 ≤
        (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    0 ≤
      (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
        Finset.sum
          (Finset.univ.filter fun j : Fin n ↦
            j ∉ I*[Hdiag])
          (fun j ↦
            (g j) ^ (2 : ℕ) /
              (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)) := by
  -- The repaired proposition carries the radicand nonnegativity as a hypothesis already.
  exact hboundary_feasible

/-- Proposition 4.1.12.

In this formalization, the quoted textbook statement is not source-faithful without an extra
boundary-feasibility hypothesis, so the main labeled result keeps only the corrected boundary
branch. Under the additional sign and radicand hypotheses selecting that branch, the canonical
perturbed resolvent branch `-(H + lamDelta δ • I)⁻¹ (g + δ e_k)` converges to the displayed
boundary point, which is then a global minimizer of the original objective. -/
theorem cubicRegularizedDiagonalPerturbedResolvent_tendsto_boundary_and_isMinimizer_of_boundaryFeasible
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible :
      0 ≤
        (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    Filter.Tendsto (fun δ : ℝ ↦ hδ(lamDelta, δ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k)) ∧
      IsMinOn
        (cubicRegularizedQuadraticObjective g H M)
        Set.univ
        (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k) := by
  have hn : n ≠ 0 := by
    intro hzero
    subst hzero
    exact Fin.elim0 k
  letI : NeZero n := ⟨hn⟩
  let s : ℝ → ℝ := fun δ : ℝ ↦ H_min[Hdiag] + lamDelta δ
  let hStar : E := cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k
  have hboundary_gap0 : 0 ≤ normalizedBoundaryGap g Hdiag M 0 := by
    simpa [normalizedBoundaryGap_zero] using hboundary_feasible
  have hs_tendsto :
      Filter.Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    exact dualShift_tendsto_zero_of_boundaryEquation
      (g := g) (Hdiag := Hdiag) (M := M) (k := k)
      lamDelta hM hk hGzero hHmin_nonpos hboundary_gap0 hopt_max
  have hgap_tendsto :
      Filter.Tendsto
        (fun δ : ℝ ↦ normalizedBoundaryGap g Hdiag M (s δ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (normalizedBoundaryGap g Hdiag M 0)) := by
    let inactive : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ j ∉ I*[Hdiag]
    have hquad_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ (4 : ℝ) * (s δ - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((4 : ℝ) * (0 - H_min[Hdiag]) ^ (2 : ℕ) / M ^ (2 : ℕ))) := by
      -- The shifted variable `sδ = H_min + λδ` tends to `0`, so `λδ` tends to `-H_min`.
      have hlam_tendsto :
          Filter.Tendsto (fun δ : ℝ ↦ lamDelta δ)
            (𝓝[>] (0 : ℝ))
            (𝓝 (-H_min[Hdiag])) := by
        have hcont :
            ContinuousAt (fun x : ℝ ↦ x - H_min[Hdiag]) 0 :=
          continuousAt_id.sub continuousAt_const
        have hcomp := hcont.tendsto.comp hs_tendsto
        convert hcomp using 1
        · ext δ
          dsimp [s]
          ring
        · ring
      have hcont :
          ContinuousAt
            (fun x : ℝ ↦ (4 : ℝ) * x ^ (2 : ℕ) / M ^ (2 : ℕ))
            (-H_min[Hdiag]) := by
        have hbase :
            ContinuousAt
              (fun x : ℝ ↦ x ^ (2 : ℕ) * ((M ^ (2 : ℕ))⁻¹ * 4))
              (-H_min[Hdiag]) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (continuousAt_id.pow 2).const_mul (((M ^ (2 : ℕ))⁻¹) * 4)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbase
      simpa [s, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using!
        hcont.tendsto.comp hlam_tendsto
    have hsum_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦
            Finset.sum inactive
              (fun j ↦
                (g j) ^ (2 : ℕ) /
                  (Hdiag j - H_min[Hdiag] + s δ) ^ (2 : ℕ)))
          (𝓝[>] (0 : ℝ))
          (𝓝
            (Finset.sum inactive
              (fun j ↦
                (g j) ^ (2 : ℕ) /
                  (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))) := by
      -- Every inactive reciprocal-square term is continuous at `s = 0`.
      refine tendsto_finset_sum inactive ?_
      intro j hj
      have hj_inactive : j ∉ I*[Hdiag] := by
        simpa [inactive, Finset.mem_filter] using hj
      have hgap_pos :
          0 < Hdiag j - H_min[Hdiag] :=
        inactive_diagonal_gap_pos (Hdiag := Hdiag) hj_inactive
      have hcont :
          ContinuousAt
            (fun x : ℝ ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag] + x) ^ (2 : ℕ))
            0 := by
        have hdenom_ne :
            (Hdiag j - H_min[Hdiag] + (0 : ℝ)) ^ (2 : ℕ) ≠ 0 := by
          simpa using pow_ne_zero 2 hgap_pos.ne'
        exact
          (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) hdenom_ne)
      simpa [s, Function.comp_def] using hcont.tendsto.comp hs_tendsto
    -- Assemble the quadratic and inactive-sum limits into the normalized gap limit.
    simpa [normalizedBoundaryGap, normalizedBoundaryGap_zero, inactive] using
      hquad_tendsto.sub hsum_tendsto
  have hcoord_tendsto :
      ∀ i : Fin n,
        Filter.Tendsto
          (fun δ : ℝ ↦ hδ(lamDelta, δ) i)
          (𝓝[>] (0 : ℝ))
          (𝓝 (hStar i)) := by
    intro i
    by_cases hik : i = k
    · subst i
      have hkcoord_eq :
          (fun δ : ℝ ↦ hδ(lamDelta, δ) k) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun δ : ℝ ↦ -Real.sqrt (normalizedBoundaryGap g Hdiag M (s δ))) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact distinguishedCoordinate_eq_negSqrtBoundaryGap
          (g := g) (Hdiag := Hdiag) (M := M) (k := k)
          lamDelta hM hk hGzero hHmin_nonpos hboundary_gap0 hopt_max hδ
      have hsqrt_tendsto :
          Filter.Tendsto
            (fun δ : ℝ ↦ -Real.sqrt (normalizedBoundaryGap g Hdiag M (s δ)))
            (𝓝[>] (0 : ℝ))
            (𝓝 (-Real.sqrt (normalizedBoundaryGap g Hdiag M 0))) := by
        exact (Real.continuous_sqrt.continuousAt.tendsto.comp hgap_tendsto).neg
      have hkstar :
          hStar k = -Real.sqrt (normalizedBoundaryGap g Hdiag M 0) := by
        dsimp [hStar]
        simpa [normalizedBoundaryGap_zero] using
          (cubicRegularizedDiagonalBoundaryMinimizer_apply
            (g := g) (Hdiag := Hdiag) (M := M) (k := k) (i := k))
      simpa [hkstar] using Filter.Tendsto.congr' hkcoord_eq.symm hsqrt_tendsto
    · by_cases hi_active : i ∈ I*[Hdiag]
      · have hzero_eq :
            (fun δ : ℝ ↦ hδ(lamDelta, δ) i) =ᶠ[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact perturbedActiveOtherCoordinate_eq_zero
            (g := g) (Hdiag := Hdiag) (M := M) (k := k)
            lamDelta hM hk hGzero hopt_max hδ hi_active hik
        have histar :
            hStar i = 0 := by
          dsimp [hStar]
          simpa [hik, hi_active] using
            (cubicRegularizedDiagonalBoundaryMinimizer_apply
              (g := g) (Hdiag := Hdiag) (M := M) (k := k) (i := i))
        simpa [histar] using Filter.Tendsto.congr' hzero_eq.symm tendsto_const_nhds
      · have hi_inactive : i ∉ I*[Hdiag] := hi_active
        have hcoord_eq :
            (fun δ : ℝ ↦ hδ(lamDelta, δ) i) =ᶠ[𝓝[>] (0 : ℝ)]
              (fun δ : ℝ ↦ -g i / (Hdiag i - H_min[Hdiag] + s δ)) := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hlam : -H_min[Hdiag] < lamDelta δ := by
            exact
              perturbed_dualMaximizer_gt_boundary
                (g := g) (Hdiag := Hdiag) (M := M) (k := k)
                lamDelta hM hk hGzero hopt_max hδ
          have hcoord :
              hδ(lamDelta, δ) i =
                -((gδ(δ)) i) / (Hdiag i + lamDelta δ) := by
            simpa using
              (cubicRegularizedDiagonalResolvent_apply
                (gδ(δ)) Hdiag (lamDelta δ) hlam i)
          change hδ(lamDelta, δ) i = _
          rw [hcoord]
          simp [hik, s, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        have hinactive_tendsto :
            Filter.Tendsto
              (fun δ : ℝ ↦ -g i / (Hdiag i - H_min[Hdiag] + s δ))
              (𝓝[>] (0 : ℝ))
              (𝓝 (-g i / (Hdiag i - H_min[Hdiag]))) := by
          have hgap_pos :
              0 < Hdiag i - H_min[Hdiag] :=
            inactive_diagonal_gap_pos (Hdiag := Hdiag) hi_inactive
          have hcont :
              ContinuousAt
                (fun x : ℝ ↦ -g i / (Hdiag i - H_min[Hdiag] + x))
                0 := by
            have hdenom_ne : Hdiag i - H_min[Hdiag] + (0 : ℝ) ≠ 0 := by
              linarith
            exact
              (continuousAt_const.div (continuousAt_const.add continuousAt_id) hdenom_ne)
          simpa [s, Function.comp_def] using hcont.tendsto.comp hs_tendsto
        have histar :
            hStar i = -g i / (Hdiag i - H_min[Hdiag]) := by
          dsimp [hStar]
          simpa [hik, hi_inactive] using
            (cubicRegularizedDiagonalBoundaryMinimizer_apply
              (g := g) (Hdiag := Hdiag) (M := M) (k := k) (i := i))
        simpa [histar] using Filter.Tendsto.congr' hcoord_eq.symm hinactive_tendsto
  have hbranch_tendsto_raw :
      Filter.Tendsto
        (fun δ : ℝ ↦ (hδ(lamDelta, δ)).ofLp)
        (𝓝[>] (0 : ℝ))
        (𝓝 hStar.ofLp) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa using hcoord_tendsto i
  have hbranch_tendsto :
      Filter.Tendsto
        (fun δ : ℝ ↦ hδ(lamDelta, δ))
        (𝓝[>] (0 : ℝ))
        (𝓝 hStar) := by
    exact
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp hbranch_tendsto_raw)
  have hδ_tendsto_zero :
      Filter.Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hobjective_cont :
      Continuous (cubicRegularizedQuadraticObjective g H M) := by
    -- The objective is built from continuous linear algebra and the cubic norm term.
    have hcoord : Continuous (fun h : E => h.ofLp) := PiLp.continuous_ofLp _ _
    have hlinear : Continuous fun h : E ↦ dotProduct g h :=
      continuous_const.dotProduct hcoord
    have hquadratic : Continuous fun h : E ↦ (1 / 2 : ℝ) * dotProduct ((H).mulVec h) h := by
      have hmulVec : Continuous fun h : E ↦ (H).mulVec h :=
        continuous_const.matrix_mulVec hcoord
      exact continuous_const.mul (hmulVec.dotProduct hcoord)
    exact (hlinear.add hquadratic).add (continuous_const.mul (continuous_norm.pow 3))
  have hmin :
      IsMinOn
        (cubicRegularizedQuadraticObjective g H M)
        Set.univ
        hStar := by
    rw [isMinOn_univ_iff]
    intro h
    have hineq_eventually :
        ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
          cubicRegularizedQuadraticObjective g H M (hδ(lamDelta, δ)) +
              δ * hδ(lamDelta, δ) k ≤
            cubicRegularizedQuadraticObjective g H M h + δ * h k := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hminδ :
          IsMinOn
            (cubicRegularizedQuadraticObjective (gδ(δ)) H M)
            Set.univ
            (hδ(lamDelta, δ)) :=
        perturbedResolventIsMinOnOfDualMaximizer
          (g := g) (Hdiag := Hdiag) (M := M) (k := k)
          lamDelta hM hk hGzero hopt_max hδ
      have hle :
          cubicRegularizedQuadraticObjective (gδ(δ)) H M (hδ(lamDelta, δ)) ≤
            cubicRegularizedQuadraticObjective (gδ(δ)) H M h :=
        (isMinOn_univ_iff.mp hminδ) h
      simpa [perturbedObjective_eq_objective_add_kCoordinate] using hle
    have hobj_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ cubicRegularizedQuadraticObjective g H M (hδ(lamDelta, δ)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (cubicRegularizedQuadraticObjective g H M hStar)) := by
      exact hobjective_cont.continuousAt.tendsto.comp hbranch_tendsto
    have hkcoord_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ hδ(lamDelta, δ) k)
          (𝓝[>] (0 : ℝ))
          (𝓝 (hStar k)) :=
      hcoord_tendsto k
    have hleft_linear_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ δ * hδ(lamDelta, δ) k)
          (𝓝[>] (0 : ℝ))
          (𝓝 0) := by
      simpa using hδ_tendsto_zero.mul hkcoord_tendsto
    have hright_linear_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ δ * h k)
          (𝓝[>] (0 : ℝ))
          (𝓝 0) := by
      simpa [mul_comm] using hδ_tendsto_zero.const_mul (h k)
    have hleft_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦
            cubicRegularizedQuadraticObjective g H M (hδ(lamDelta, δ)) +
              δ * hδ(lamDelta, δ) k)
          (𝓝[>] (0 : ℝ))
          (𝓝 (cubicRegularizedQuadraticObjective g H M hStar)) := by
      simpa using hobj_tendsto.add hleft_linear_tendsto
    have hright_tendsto :
        Filter.Tendsto
          (fun δ : ℝ ↦ cubicRegularizedQuadraticObjective g H M h + δ * h k)
          (𝓝[>] (0 : ℝ))
          (𝓝 (cubicRegularizedQuadraticObjective g H M h)) := by
      simpa using tendsto_const_nhds.add hright_linear_tendsto
    exact le_of_tendsto_of_tendsto hleft_tendsto hright_tendsto hineq_eventually
  exact ⟨by simpa [hStar] using hbranch_tendsto, by simpa [hStar] using hmin⟩

/-- Auxiliary bridge theorem for Proposition 4.1.12: if a chosen perturbed minimizer family
`hStarDelta` is represented by the canonical resolvent branch on `δ > 0`, then the auxiliary
boundary-feasible conclusion transports to `hStarDelta`. -/
theorem
    cubicRegularizedDiagonalPerturbedMinimizer_tendsto_boundary_and_isMinimizer_of_boundaryFeasible
    (lamDelta : ℝ → ℝ)
    (hStarDelta : ℝ → E)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible :
      0 ≤
        (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    (hmin :
      ∀ {δ : ℝ}, 0 < δ →
        IsMinOn
          (cubicRegularizedQuadraticObjective (gδ(δ)) H M)
          Set.univ
          (hStarDelta δ))
    (hrepr :
      ∀ {δ : ℝ}, 0 < δ →
        hStarDelta δ = hδ(lamDelta,δ))
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    Filter.Tendsto hStarDelta
        (𝓝[>] (0 : ℝ))
        (𝓝 (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k)) ∧
      IsMinOn
        (cubicRegularizedQuadraticObjective g H M)
        Set.univ
        (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k) := by
  -- Transport the boundary-feasible conclusion along the eventual equality `hStarDelta = hδ`.
  have hmain :=
    cubicRegularizedDiagonalPerturbedResolvent_tendsto_boundary_and_isMinimizer_of_boundaryFeasible
      g Hdiag M k lamDelta hM hk hGzero hHmin_nonpos hboundary_feasible hopt_max
  have hrepr_eventually :
      hStarDelta =ᶠ[𝓝[>] (0 : ℝ)] (fun δ : ℝ ↦ hδ(lamDelta, δ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hrepr hδ
  refine ⟨Filter.Tendsto.congr' hrepr_eventually.symm hmain.1, hmain.2⟩

/-- Consequence of the auxiliary boundary-feasible branch theorem for Proposition 4.1.12:
assuming the boundary-feasible regime
`H_min[Hdiag] ≤ 0` together with the displayed radicand nonnegativity, the perturbed minimizers
attached to the corresponding dual branch `λ_δ* = lamDelta δ` converge as `δ → 0+` to the
displayed boundary point. -/
theorem cubicRegularizedDiagonalPerturbedMinimizer_tendsto_boundaryMinimizer
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible :
      0 ≤
        (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    Filter.Tendsto (fun δ : ℝ ↦ hδ(lamDelta, δ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k)) := by
  exact
    (cubicRegularizedDiagonalPerturbedResolvent_tendsto_boundary_and_isMinimizer_of_boundaryFeasible
      g Hdiag M k lamDelta hM hk hGzero hHmin_nonpos hboundary_feasible hopt_max).1

/-- Consequence of the auxiliary boundary-feasible branch theorem for Proposition 4.1.12:
assuming the boundary-feasible regime
`H_min[Hdiag] ≤ 0` together with the displayed radicand nonnegativity, the boundary limit point
coming from the corresponding perturbed dual branch is a global minimizer of the original
cubic-regularized quadratic problem. -/
theorem cubicRegularizedDiagonalBoundaryMinimizer_isMinimizer_of_perturbedMinimizers
    (lamDelta : ℝ → ℝ)
    (hM : 0 < M)
    (hk : k ∈ I*[Hdiag])
    (hGzero : G²[g;Hdiag] = 0)
    (hHmin_nonpos : H_min[Hdiag] ≤ 0)
    (hboundary_feasible :
      0 ≤
        (4 : ℝ) * H_min[Hdiag] ^ (2 : ℕ) / M ^ (2 : ℕ) -
          Finset.sum
            (Finset.univ.filter fun j : Fin n ↦
              j ∉ I*[Hdiag])
            (fun j ↦
              (g j) ^ (2 : ℕ) /
                (Hdiag j - H_min[Hdiag]) ^ (2 : ℕ)))
    (hopt_max :
      ∀ {δ : ℝ}, 0 < δ →
        IsMaxOn
          (cubicRegularizedQuadraticDualFunction (gδ(δ)) H M)
          Dplus(gδ(δ))
          (lamDelta δ)) :
    IsMinOn
      (cubicRegularizedQuadraticObjective g H M)
      Set.univ
      (cubicRegularizedDiagonalBoundaryMinimizer g Hdiag M k) := by
  exact
    (cubicRegularizedDiagonalPerturbedResolvent_tendsto_boundary_and_isMinimizer_of_boundaryFeasible
      g Hdiag M k lamDelta hM hk hGzero hHmin_nonpos hboundary_feasible hopt_max).2

end
