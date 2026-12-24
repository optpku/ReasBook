/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap28.Example_28_18

open Filter
open Set
open scoped InnerProductSpace Pointwise Topology

noncomputable section

universe u v

namespace ERealFunction

section EqualityConstrainedBestApproximationPrimalDualAlgorithm

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Membership in `sri (L '' C)` forces the source set `C` to be nonempty. -/
private theorem nonempty_of_mem_sri_image
    (C : Set H) (r : K) (L : H →L[ℝ] K)
    (hsri : r ∈ Set.strongRelativeInterior (L '' C)) :
    C.Nonempty := by
  obtain ⟨x, hx, _⟩ := (Set.mem_strongRelativeInterior_iff.1 hsri).1
  exact ⟨x, hx⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- Translating the strong-relative-interior point `r ∈ L '' C` to the origin yields the
regularity set `L '' C - {r}` used by Example 28.18. -/
private theorem zero_mem_sri_image_sub_singleton_of_mem_sri_image
    (C : Set H) (r : K) (L : H →L[ℝ] K)
    (hsri : r ∈ Set.strongRelativeInterior (L '' C)) :
    (0 : K) ∈ Set.strongRelativeInterior (L '' C - ({r} : Set K)) := by
  rcases Set.mem_strongRelativeInterior_iff.mp hsri with ⟨hr_image, hcone⟩
  refine Set.mem_strongRelativeInterior_iff.mpr ⟨?_, ?_⟩
  · exact Set.mem_sub.mpr ⟨r, hr_image, r, by simp, sub_self r⟩
  · simpa using hcone

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] in
/-- The singleton constraint set `{r}` is nonempty. -/
private theorem singleton_nonempty (r : K) : ({r} : Set K).Nonempty :=
  ⟨r, by simp⟩

variable {C : Set H} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (z : H) {r : K} (L : H →L[ℝ] K)
variable (hsri : r ∈ Set.strongRelativeInterior (L '' C))

local notation "hsri0" => zero_mem_sri_image_sub_singleton_of_mem_sri_image C r L hsri
local notation "hC_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex
    (nonempty_of_mem_sri_image C r L hsri) hC_closed hC_convex
local notation "hD_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex
    (singleton_nonempty r) isClosed_singleton (convex_singleton r)

local notation "P_C" => P[C, hC_cheb]
local notation "BestApproximationOrbit" =>
  IsBestApproximationPrimalDualOrbit
    hC_closed hC_convex isClosed_singleton (convex_singleton r) z L hsri0

/-- A pair of sequences `x` and `v` satisfies the primal-dual recursion `(28.73)` for the
equality-constrained best-approximation problem attached to `C`, `z`, `r`, `L`, and `v0`. -/
structure IsEqualityConstrainedBestApproximationOrbit
    (v0 : K) (x : ℕ → H) (v : ℕ → K) : Prop where
  /-- The dual orbit starts at the prescribed point `v0`. -/
  v_zero : v 0 = v0
  /-- The primal update is `x_n = P_C(z - L^* v_n)`. -/
  x_eq (n : ℕ) : x n = P_C (z - L.adjoint (v n))
  /-- The dual update is `v_(n+1) = v_n + L x_n - r`. -/
  v_succ_eq (n : ℕ) : v (n + 1) = v n + (L (x n) - r)

namespace IsEqualityConstrainedBestApproximationOrbit

/-- The recursion `(28.73)` is the singleton-constraint specialization of Example 28.18 with
`D = {r}`, `γ = 1`, and `λ = 1`. -/
theorem toIsBestApproximationPrimalDualOrbit
    {v0 : K} {x : ℕ → H} {v : ℕ → K}
    (hOrbit :
      IsEqualityConstrainedBestApproximationOrbit
        hC_closed hC_convex z L hsri v0 x v) :
    BestApproximationOrbit (1 : PosReal) (1 : ℝ) v0 x v := by
  refine ⟨hOrbit.v_zero, hOrbit.x_eq, ?_⟩
  intro n
  simpa [projectionPoint_singleton_eq] using hOrbit.v_succ_eq n

/-- Conversely, the `D = {r}`, `γ = 1`, `λ = 1` specialization of Example 28.18 recovers the
source recursion `(28.73)`. -/
theorem ofIsBestApproximationPrimalDualOrbit
    {v0 : K} {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationOrbit (1 : PosReal) (1 : ℝ) v0 x v) :
    IsEqualityConstrainedBestApproximationOrbit
      hC_closed hC_convex z L hsri v0 x v := by
  refine ⟨hOrbit.v_zero, hOrbit.x_eq, ?_⟩
  intro n
  simpa [projectionPoint_singleton_eq] using hOrbit.v_succ_eq n

/-- The source recursion `(28.73)` and the singleton-constraint specialization of Example 28.18
are equivalent. -/
theorem iff_isBestApproximationPrimalDualOrbit
    {v0 : K} {x : ℕ → H} {v : ℕ → K} :
    IsEqualityConstrainedBestApproximationOrbit
        hC_closed hC_convex z L hsri v0 x v ↔
      BestApproximationOrbit (1 : PosReal) (1 : ℝ) v0 x v := by
  constructor
  · intro hOrbit
    exact hOrbit.toIsBestApproximationPrimalDualOrbit
  · intro hOrbit
    exact IsEqualityConstrainedBestApproximationOrbit.ofIsBestApproximationPrimalDualOrbit
      hC_closed hC_convex z L hsri hOrbit

end IsEqualityConstrainedBestApproximationOrbit

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Example 28.19: if `‖L‖ = 1`, then the step size `γ = 1` satisfies `γ < 2 / ‖L‖²`. -/
private lemma one_lt_stepSizeBound (hL_norm : ‖L‖ = 1) :
    (((1 : PosReal) : ℝ)) < 2 / ‖L‖ ^ (2 : ℕ) := by
  change (1 : ℝ) < _
  rw [hL_norm]
  norm_num

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Example 28.19: if `‖L‖ = 1`, then `λ = 1` lies in the interval `]0, 3 / 2[`. -/
private lemma one_mem_relaxationInterval (hL_norm : ‖L‖ = 1) :
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ)
      (proximalCompositePrimalDualRelaxationBound (1 : PosReal) L) := by
  rw [proximalCompositePrimalDualRelaxationBound_eq, hL_norm]
  change 0 < (1 : ℝ) ∧ (1 : ℝ) < 2 - 1 * 1 ^ (2 : ℕ) / 2
  norm_num

/-- Example 28.19 (1): let `C` be a closed convex subset of `H`, let `z ∈ H`, let `r ∈ K`, and
let `L : H →L[ℝ] K` satisfy `‖L‖ = 1` and `r ∈ sri (L '' C)`. Let `(x, v)` satisfy the recursion
`(28.73)`. Then `(v_n)` converges weakly to a minimizer `vbar` of `(28.72)`, and the unique
solution `xbar` of `(28.71)` satisfies `xbar = P_C(z - L^* vbar)`. -/
theorem equalityConstrainedBestApproximation_exists_weakDualLimit
    (hL_norm : ‖L‖ = 1)
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit :
      IsEqualityConstrainedBestApproximationOrbit
        hC_closed hC_convex z L hsri v0 x v) :
    ∃ vbar ∈ Argmin (bestApproximationDualObjective C ({r} : Set K) z L),
      ∃ xbar ∈
          Argmin[bestApproximationFeasibleSet C ({r} : Set K) L]
            (bestApproximationPrimalObjective z) ∩
            ({P_C (z - L.adjoint vbar)} : Set H),
        Tendsto (fun n : ℕ ↦ toWeakSpace ℝ K (v n)) atTop
          (𝓝 (toWeakSpace ℝ K vbar)) :=
  bestApproximationPrimalDual_exists_weakDualLimit hC_closed hC_convex isClosed_singleton
    (convex_singleton r) z L hsri0 (1 : PosReal) (one_lt_stepSizeBound L hL_norm) (1 : ℝ)
    (one_mem_relaxationInterval L hL_norm) v0 hOrbit.toIsBestApproximationPrimalDualOrbit

/-- Example 28.19 (2): under the hypotheses of Example 28.19, the primal solution of `(28.71)`
is unique. -/
theorem equalityConstrainedBestApproximation_primalArgmin_singleton
    (hL_norm : ‖L‖ = 1)
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit :
      IsEqualityConstrainedBestApproximationOrbit
        hC_closed hC_convex z L hsri v0 x v) :
    ∃ xbar ∈
        Argmin[bestApproximationFeasibleSet C ({r} : Set K) L]
          (bestApproximationPrimalObjective z),
      Argmin[bestApproximationFeasibleSet C ({r} : Set K) L]
        (bestApproximationPrimalObjective z) = ({xbar} : Set H) :=
  bestApproximationPrimalDual_primalArgmin_singleton hC_closed hC_convex isClosed_singleton
    (convex_singleton r) z L hsri0 (1 : PosReal) (one_lt_stepSizeBound L hL_norm) (1 : ℝ)
    (one_mem_relaxationInterval L hL_norm) v0 hOrbit.toIsBestApproximationPrimalDualOrbit

/-- Example 28.19 (3): under the hypotheses of Example 28.19, the primal iterates `(x_n)`
converge strongly to the unique minimizer `xbar` of `(28.71)`. -/
theorem equalityConstrainedBestApproximation_exists_strongPrimalLimit
    (hL_norm : ‖L‖ = 1)
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit :
      IsEqualityConstrainedBestApproximationOrbit
        hC_closed hC_convex z L hsri v0 x v) :
    ∃ xbar ∈
        Argmin[bestApproximationFeasibleSet C ({r} : Set K) L]
          (bestApproximationPrimalObjective z),
      Argmin[bestApproximationFeasibleSet C ({r} : Set K) L]
        (bestApproximationPrimalObjective z) = ({xbar} : Set H) ∧
        Tendsto x atTop (𝓝 xbar) :=
  bestApproximationPrimalDual_exists_strongPrimalLimit hC_closed hC_convex isClosed_singleton
    (convex_singleton r) z L hsri0 (1 : PosReal) (one_lt_stepSizeBound L hL_norm) (1 : ℝ)
    (one_mem_relaxationInterval L hL_norm) v0 hOrbit.toIsBestApproximationPrimalDualOrbit

end EqualityConstrainedBestApproximationPrimalDualAlgorithm

end ERealFunction
