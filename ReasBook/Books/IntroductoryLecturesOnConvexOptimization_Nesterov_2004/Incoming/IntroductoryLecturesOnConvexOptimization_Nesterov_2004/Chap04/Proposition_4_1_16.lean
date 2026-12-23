/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_17
import ReasLib.Optimization.Algorithms.RegularizedNewton.BacktrackingComplexity

open scoped BigOperators
open RegularizedNewton

universe u

namespace CubicRegularizationBacktracking

/- Proposition 4.1.16 lies in the finite-horizon conservative cubic-regularization backtracking
complexity domain.

Sampled owner declarations:
* `RegularizedNewton.acceptingParameters` and
  `RegularizedNewton.mem_acceptingParameters_iff` in `Definition_4_1_16`, the canonical
  acceptance-set owner and view;
* `CubicRegularizationBacktracking.acceptingExponents`,
  `CubicRegularizationBacktracking.index`, and
  `CubicRegularizationBacktracking.nextRegularization` in `Definition_4_1_17`, the chapter owner
  API for the accepted-exponent set, its least element, and the conservative update
  `M_(k+1) = max {L₀, hat M_k / 2}`;
* `CubicRegularizationMethod.regularization_mem_Icc` in `Algorithm_4_1_5`, the nearby chapter
  pattern where regularization bounds remain theorem-level trajectory data rather than a second
  local owner.

Best owner abstraction:
* source-facing: the finite-horizon conservative complexity statement for a regularization
  schedule `M₀, …, M_(N+1)` and iterate sequence `x₀, x₁, …`;
* core/canonical: `RegularizedNewton.acceptingParameters` for automatic acceptance and
  `CubicRegularizationBacktracking.nextRegularization` for the conservative parameter update;
* bridge/view: `CubicRegularizationBacktracking.IsNextRegularization`, which records the
  witness-free conservative one-step update used by the finite-horizon trajectory hypotheses.

Primitive data:
* the iterate sequence `x₀, x₁, …`;
* the regularization sequence `M₀, M₁, …`;
* the initial bound `M₀ ∈ [L₀, 2L]`;
* the theorem-level conservative update law
  `IsNextRegularization ... x_k M_k L₀ M_(k+1)`.

Derived API:
* automatic acceptance above `L`, phrased directly through `acceptingParameters`;
* existence of accepted exponents at each step under the automatic-acceptance hypothesis;
* propagated interval bounds, the intrinsic endpoint-ratio control on total backtracking
  increments, and the resulting conservative bound on computed trial maps.

Source/core/bridge triage:
* source-facing: the total-backtracking and total-trial-mapping bounds in Proposition 4.1.16;
* core/canonical: `RegularizedNewton.acceptingParameters` and
  `CubicRegularizationBacktracking.nextRegularization`;
* bridge/view: `CubicRegularizationBacktracking.IsNextRegularization`.
-/

#check (_root_.CubicRegularizationBacktracking.L_pos_of_regularization_zero_mem_Icc :
  ∀ {regularization : ℕ → ℝ} {L0 L : ℝ}
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    0 < L)

#check (_root_.CubicRegularizationBacktracking.acceptingExponents_nonempty_of_mem_Icc :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hL0 : 0 < L0)
    {k : ℕ} (hk : k ≤ N)
    (hk_regularization : regularization k ∈ Set.Icc L0 (2 * L)),
    (acceptingExponents f stepMap modelValue (x k) (regularization k)).Nonempty)

#check (_root_.CubicRegularizationBacktracking.acceptedRegularization_div_two_le_L_of_mem_Icc :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0)
    {k : ℕ} (hk : k ≤ N)
    (hk_regularization : regularization k ∈ Set.Icc L0 (2 * L))
    (hAccepts : (acceptingExponents f stepMap modelValue (x k) (regularization k)).Nonempty),
    acceptedRegularization f stepMap modelValue (x k) (regularization k) hAccepts / 2 ≤ L)

#check (_root_.CubicRegularizationBacktracking.regularization_mem_Icc :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    ∀ k : ℕ, k ≤ N + 1 → regularization k ∈ Set.Icc L0 (2 * L))

#check (_root_.CubicRegularizationBacktracking.regularization_le_two_mul_L :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    ∀ k : ℕ, k ≤ N + 1 → regularization k ≤ 2 * L)

#check (_root_.CubicRegularizationBacktracking.acceptingExponents_nonempty :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0)
    {k : ℕ} (hk : k ≤ N),
    (acceptingExponents f stepMap modelValue (x k) (regularization k)).Nonempty)

#check (_root_.CubicRegularizationBacktracking.totalBacktrackingIncrements :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    ℕ)

#check (_root_.CubicRegularizationBacktracking.totalComputedMappings :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    ℕ)

#check (_root_.CubicRegularizationBacktracking.sum_range_logb_ratio_eq_logb_endpoint_ratio :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0)
    (hregularization_pos : ∀ k : ℕ, k ≤ N + 1 → 0 < regularization k),
    Finset.sum (Finset.range (N + 1))
      (fun k ↦ Real.logb 2 (regularization (k + 1) / regularization k)) =
        Real.logb 2 (regularization (N + 1) / regularization 0))

#check (_root_.CubicRegularizationBacktracking.index_le_one_add_logb_ratio_of_mem_Icc :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0)
    {k : ℕ} (hk : k ≤ N)
    (hk_regularization : regularization k ∈ Set.Icc L0 (2 * L))
    (hAccepts : (acceptingExponents f stepMap modelValue (x k) (regularization k)).Nonempty),
    (index f stepMap modelValue (x k) (regularization k) hAccepts : ℝ) ≤
      1 + Real.logb 2 (regularization (k + 1) / regularization k))

#check (_root_.CubicRegularizationBacktracking.totalBacktrackingIncrements_le_numSteps_add_logb_endpoint_ratio :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    (totalBacktrackingIncrements
      htrajectory hautomatic hregularization_zero_mem_Icc hL0 : ℝ) ≤
      (N + 1 : ℝ) + Real.logb 2 (regularization (N + 1) / regularization 0))

#check (_root_.CubicRegularizationBacktracking.totalBacktrackingIncrements_le_numSteps_add_logb_double_ratio :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    (totalBacktrackingIncrements
      htrajectory hautomatic hregularization_zero_mem_Icc hL0 : ℝ) ≤
      (N + 1 : ℝ) + Real.logb 2 ((2 * L) / L0))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_1_16.lean

Proposition 4.1.16: for the conservative backtracking rule, if the acceptance inequality holds
for every tested parameter `M ≥ L` and the initial regularization satisfies `M₀ ∈ [L₀, 2L]`,
then the total number of computed trial mappings `T_M` through iteration `N` is at most
`2 (N + 1) + log₂ (2L / L₀)`.
-/
#check (_root_.CubicRegularizationBacktracking.totalComputedMappings_le_two_mul_numSteps_add_logb :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ}
    {x : ℕ → X} {regularization : ℕ → ℝ} {L0 L : ℝ} {N : ℕ}
    (htrajectory :
      ∀ i : Fin (N + 1),
        IsNextRegularization
          f stepMap modelValue (x i.1) (regularization i.1) L0
          (regularization (i.1 + 1)))
    (hautomatic :
      ∀ k : ℕ, k ≤ N → ∀ ⦃M : ℝ⦄,
        M ∈ Set.Ici L →
          M ∈ acceptingParameters f stepMap modelValue (x k))
    (hregularization_zero_mem_Icc : regularization 0 ∈ Set.Icc L0 (2 * L))
    (hL0 : 0 < L0),
    (totalComputedMappings
      htrajectory hautomatic hregularization_zero_mem_Icc hL0 : ℝ) ≤
      (2 : ℝ) * (N + 1 : ℝ) + Real.logb 2 ((2 * L) / L0))

end CubicRegularizationBacktracking
