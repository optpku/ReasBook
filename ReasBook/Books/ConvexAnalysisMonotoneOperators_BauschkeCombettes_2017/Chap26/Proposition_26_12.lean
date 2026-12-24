/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Corollary_3_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Corollary_5_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Example_20_26
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Theorem_26_11

open EuclideanGeometry
open Filter
open Function
open ERealFunction
open scoped BigOperators InnerProductSpace Pointwise Set SetValuedOperator Topology

universe u

namespace SetValuedOperator

noncomputable section

variable {m : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "ProductSpace" => lp (fun _ : Fin m ↦ H) 2
local notation "DiagonalSet" =>
  (((diagonalSubmodule : Submodule ℝ ProductSpace) : Set ProductSpace))
abbrev diagonalAffineSubspace : AffineSubspace ℝ ProductSpace :=
  ((diagonalSubmodule : Submodule ℝ ProductSpace).toAffineSubspace)

/-- Helper for Proposition 26.12: evaluating a diagonal point at any coordinate recovers the
underlying vector. -/
@[simp] theorem coordinateCLM_diagonalPoint (i : Fin m) (z : H) :
    coordinateCLM i (diagonalPoint z) = z := by
  -- The coordinate map reads one entry of the constant diagonal family.
  simp [coordinateCLM_apply, diagonalPoint_apply]

/-- Helper for Proposition 26.12: the diagonal affine subspace is nonempty. -/
theorem diagonalAffineSubspace_nonempty :
    (((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace)).Nonempty := by
  refine ⟨0, ?_⟩
  exact (Submodule.mem_toAffineSubspace).2 (by simp)

/-- The sequences `p`, `x`, `q`, and `y` satisfy the parallel splitting recursion `(26.45)` for
the finite family `A`, relaxation parameters `lam`, step size `γ`, and initial family `y0`. -/
structure IsParallelSplittingOrbit
    (A : Fin m → SetValuedOperator H H) (hA : ∀ i, Maximal IsMonotone (A i))
    (lam : ℕ → ℝ) (γ : PosReal) (y0 : ProductSpace)
    (p q : ℕ → H) (x y : ℕ → ProductSpace) : Prop where
  /-- The orbit starts from the prescribed family `y0`. -/
  y_zero : y 0 = y0
  /-- The averaged family is `pₙ = m⁻¹ • ∑ i, yₙᵢ`. -/
  p_eq (n : ℕ) : p n = (m : ℝ)⁻¹ • ∑ i, y n i
  /-- The componentwise backward step is `xₙᵢ = J_{γ Aᵢ}(yₙᵢ)`. -/
  x_eq (n : ℕ) (i : Fin m) : x n i = resolventMap (A i) (hA i) γ (y n i)
  /-- The averaged backward step is `qₙ = m⁻¹ • ∑ i, xₙᵢ`. -/
  q_eq (n : ℕ) : q n = (m : ℝ)⁻¹ • ∑ i, x n i
  /-- The relaxed update is `yₙ₊₁,ᵢ = yₙᵢ + λₙ (2 qₙ - pₙ - xₙᵢ)`. -/
  y_succ_eq (n : ℕ) (i : Fin m) :
    y (n + 1) i = y n i + lam n • ((2 : ℝ) • q n - p n - x n i)

/-- The diagonal normal cone is maximally monotone in the product Hilbert space. -/
theorem diagonalNormalCone_maximal :
    Maximal IsMonotone
      (Set.normalCone DiagonalSet
        : SetValuedOperator ProductSpace ProductSpace) := by
  exact Set.normalCone_isMaximallyMonotone
    ⟨0, by simp⟩
    isClosed_diagonalSubmodule
    diagonalSubmodule.convex

namespace IsParallelSplittingOrbit

/-- The diagonal projection of the product-space orbit is the constant family with value `p n`. -/
theorem diagonal_starProjection_eq
    {A : Fin m → SetValuedOperator H H} {hA : ∀ i, Maximal IsMonotone (A i)}
    {lam : ℕ → ℝ} {γ : PosReal} {y0 : ProductSpace}
    {p q : ℕ → H} {x y : ℕ → ProductSpace}
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) (n : ℕ) :
    diagonalSubmodule.starProjection (y n) = diagonalPoint (p n) := by
  simpa [hOrbit.p_eq n] using
    starProjection_diagonalSubmodule_eq_diagonalPoint_average (y n)

/-- Helper for Proposition 26.12: the product-space resolvent of `familyOperator A` along the
parallel splitting orbit is exactly the backward step `x n`. -/
theorem familyOperator_resolvent_eq_backwardStep
    {A : Fin m → SetValuedOperator H H} {hA : ∀ i, Maximal IsMonotone (A i)}
    {lam : ℕ → ℝ} {γ : PosReal} {y0 : ProductSpace}
    {p q : ℕ → H} {x y : ℕ → ProductSpace}
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) (n : ℕ) :
    resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ (y n) = x n := by
  have hscaled :
      ((γ : ℝ) • familyOperator A : SetValuedOperator ProductSpace ProductSpace) =
        familyOperator (fun i ↦ ((γ : ℝ) • A i)) := by
    ext z u
    constructor
    · intro hu
      rw [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne', mem_familyOperator_iff] at hu
      rw [mem_familyOperator_iff]
      intro i
      have hui := hu i
      rw [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne']
      exact hui
    · intro hu
      rw [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne', mem_familyOperator_iff]
      intro i
      simpa [Pi.smul_apply, Set.mem_smul_set_iff_inv_smul_mem₀ γ.2.ne'] using hu i
  have hmem :
      resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ (y n) ∈
        J[((γ : ℝ) • familyOperator A)] (y n) := by
    -- The maximal-monotone realizer is the unique point of the scaled resolvent singleton.
    rw [resolvent_smul_eq_singleton_resolventMap_of_maximal
      (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ (y n)]
    simp
  rw [hscaled, resolvent_familyOperator_eq_familyOperator_resolvent, mem_familyOperator_iff] at hmem
  ext i
  have hi := hmem i
  rw [resolvent_smul_eq_singleton_resolventMap_of_maximal (A i) (hA i) γ (y n i)] at hi
  simpa [hOrbit.x_eq n i] using hi

/-- Helper for Proposition 26.12: projecting `2 • x n - y n` onto the diagonal submodule yields
the constant family with value `2 • q n - p n`. -/
theorem diagonalStarProjection_twoPrimalSub_eq
    {A : Fin m → SetValuedOperator H H} {hA : ∀ i, Maximal IsMonotone (A i)}
    {lam : ℕ → ℝ} {γ : PosReal} {y0 : ProductSpace}
    {p q : ℕ → H} {x y : ℕ → ProductSpace}
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) (n : ℕ) :
    diagonalSubmodule.starProjection ((2 : ℝ) • x n - y n) =
      diagonalPoint ((2 : ℝ) • q n - p n) := by
  -- Normalize the diagonal average of `2 • x n - y n` into the source averages `q n` and `p n`.
  rw [starProjection_diagonalSubmodule_eq_diagonalPoint_average]
  ext i
  simp only [diagonalPoint_apply, hOrbit.q_eq n, hOrbit.p_eq n, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply]
  calc
    (m : ℝ)⁻¹ • ∑ j, ((2 : ℝ) • x n j - y n j)
        = (m : ℝ)⁻¹ • ((2 : ℝ) • ∑ j, x n j - ∑ j, y n j) := by
            rw [Finset.sum_sub_distrib, Finset.smul_sum]
    _ = (2 : ℝ) • ((m : ℝ)⁻¹ • ∑ j, x n j) - (m : ℝ)⁻¹ • ∑ j, y n j := by
          rw [smul_sub, smul_smul, smul_smul]
          have hcomm : (m : ℝ)⁻¹ * 2 = 2 * (m : ℝ)⁻¹ := by ring
          rw [hcomm]

/-- Helper for Proposition 26.12: the affine projector onto the diagonal affine subspace agrees
with the diagonal star projection. -/
theorem diagonalAffineProjector_eq_starProjection
    (hC_closed :
      IsClosed
        ((((diagonalSubmodule : Submodule ℝ ProductSpace).toAffineSubspace :
            AffineSubspace ℝ ProductSpace) : Set ProductSpace)))
    (z : ProductSpace) :
    P[((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace),
      isChebyshev_of_nonempty_isClosed_convex
        (diagonalAffineSubspace_nonempty (m := m) (H := H))
        hC_closed diagonalAffineSubspace.convex] z =
      diagonalSubmodule.starProjection z := by
  let C : AffineSubspace ℝ ProductSpace := diagonalAffineSubspace
  have hC_nonempty : (C : Set ProductSpace).Nonempty := by
    simpa [C] using (diagonalAffineSubspace_nonempty (m := m) (H := H))
  let hC_cheb : IsChebyshev (C : Set ProductSpace) :=
    isChebyshev_of_nonempty_isClosed_convex
      hC_nonempty
      hC_closed C.convex
  letI : Nonempty C := nonempty_subtype.mpr hC_nonempty
  letI : C.direction.HasOrthogonalProjection := by
    simpa [C, diagonalAffineSubspace, Submodule.toAffineSubspace_direction] using
      (inferInstance : (diagonalSubmodule : Submodule ℝ ProductSpace).HasOrthogonalProjection)
  have horth :
      (orthogonalProjection C z : ProductSpace) = diagonalSubmodule.starProjection z := by
    -- Compare the diagonal affine orthogonal projection directly with the
    -- diagonal star projection instead of introducing an existential Chebyshev witness.
    refine (coe_orthogonalProjection_eq_iff_mem).2 ?_
    constructor
    · exact (Submodule.mem_toAffineSubspace).2 (diagonalSubmodule.starProjection_apply_mem z)
    · simpa [C, diagonalAffineSubspace, Submodule.toAffineSubspace_direction] using
        (diagonalSubmodule.sub_starProjection_mem_orthogonal z)
  -- Replace the metric projector by the affine orthogonal projection and then by `starProjection`.
  rw [projectionPoint_eq_orthogonalProjection_of_nonempty_isClosed_affineSubspace
    hC_nonempty
    hC_closed z]
  simpa [C] using horth

/-- Helper for Proposition 26.12: the diagonal normal-cone resolvent is the diagonal
orthogonal projection, hence the diagonal star projection. -/
theorem diagonalAffineSubspace_closed :
    IsClosed
      ((((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace))) :=
  isClosed_diagonalSubmodule

/-- Helper for Proposition 26.12: the diagonal affine normal cone is maximally monotone. -/
theorem diagonalAffineNormalCone_maximal :
    Maximal IsMonotone
      N[(((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace))] :=
  diagonalNormalCone_maximal (m := m) (H := H)

/-- Helper for Proposition 26.12: the diagonal normal-cone resolvent is the metric projector onto
the diagonal affine subspace. -/
theorem diagonalNormalCone_resolvent_eq_projectionPoint
    (γ : PosReal) (z : ProductSpace) :
    resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ z =
      P[((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace),
        isChebyshev_of_nonempty_isClosed_convex
          (diagonalAffineSubspace_nonempty (m := m) (H := H))
          (diagonalAffineSubspace_closed (m := m) (H := H))
          diagonalAffineSubspace.convex] z := by
  have hset :
      DiagonalSet =
        ((diagonalAffineSubspace : AffineSubspace ℝ ProductSpace) : Set ProductSpace) := by
    ext x
    exact (Submodule.mem_toAffineSubspace).symm
  have hcongr :
      ∀ (S₁ S₂ : Set ProductSpace) (h : S₁ = S₂)
        (h1 : Maximal IsMonotone (Set.normalCone S₁))
        (h2 : Maximal IsMonotone (Set.normalCone S₂)),
        resolventMap (Set.normalCone S₁) h1 γ z = resolventMap (Set.normalCone S₂) h2 γ z := by
    rintro S _ rfl h1 h2
    rfl
  rw [hcongr DiagonalSet _ hset diagonalNormalCone_maximal
    (diagonalAffineNormalCone_maximal (m := m) (H := H))]
  exact resolventMap_normalConeAffine_eq_projectionPoint
    (C := diagonalAffineSubspace)
    (hC_nonempty := diagonalAffineSubspace_nonempty (m := m) (H := H))
    (hC_closed := diagonalAffineSubspace_closed (m := m) (H := H))
    (γ := γ) z

/-- Helper for Proposition 26.12: the diagonal normal-cone resolvent is the diagonal
orthogonal projection, hence the diagonal star projection. -/
theorem diagonalNormalCone_resolvent_eq_starProjection
    (γ : PosReal) (z : ProductSpace) :
    resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ z =
      diagonalSubmodule.starProjection z := by
  rw [diagonalNormalCone_resolvent_eq_projectionPoint (m := m) (H := H) (γ := γ)]
  exact diagonalAffineProjector_eq_starProjection
    (hC_closed := diagonalAffineSubspace_closed (m := m) (H := H)) z

/-- The `y`-sequence of `(26.45)` is the Chapter 26 Douglas--Rachford orbit on the product space
for the diagonal normal cone and the family operator. -/
theorem y_eq_douglasRachfordIteration
    {A : Fin m → SetValuedOperator H H} {hA : ∀ i, Maximal IsMonotone (A i)}
    {lam : ℕ → ℝ} {γ : PosReal} {y0 : ProductSpace}
    {p q : ℕ → H} {x y : ℕ → ProductSpace}
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) :
    y =
      douglasRachfordIteration
        (Set.normalCone DiagonalSet)
        (familyOperator A)
        diagonalNormalCone_maximal
        (familyOperator_maximal_of_maximal A hA) γ lam y0 := by
  funext n
  induction n with
  | zero =>
      -- Both recursions start from the prescribed initial family `y0`.
      exact hOrbit.y_zero
  | succ n ih =>
      have ih' :
          relaxedOperatorIteration
            (fun _ ↦
              douglasRachfordOperator
                (resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ)
                (resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ))
            lam y0 n =
            y n := by
        simpa [douglasRachfordIteration] using ih.symm
      have hdiag_step :
          resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ
            ((2 : ℝ) •
                resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ
                  (y n) -
              y n) =
            diagonalPoint ((2 : ℝ) • q n - p n) := by
        rw [diagonalNormalCone_resolvent_eq_starProjection (m := m) (H := H) (γ := γ)]
        rw [hOrbit.familyOperator_resolvent_eq_backwardStep n,
          hOrbit.diagonalStarProjection_twoPrimalSub_eq n]
      have hdiag_step' :
          resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ
            ((2 : ℝ) • x n - y n) =
            diagonalPoint ((2 : ℝ) • q n - p n) := by
        simpa [hOrbit.familyOperator_resolvent_eq_backwardStep n] using hdiag_step
      ext i
      -- Rewrite both successor formulas to the same coordinatewise relaxed update.
      rw [hOrbit.y_succ_eq n, douglasRachfordIteration, relaxedOperatorIteration_succ, ih']
      change
        y n i + lam n • ((2 : ℝ) • q n - p n - x n i) =
          (y n + lam n •
            (douglasRachfordOperator
                (resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ)
                (resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ)
                (y n) -
              y n)) i
      rw [douglasRachfordOperator_apply, hOrbit.familyOperator_resolvent_eq_backwardStep n]
      have hcoord :
          (resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ
            ((2 : ℝ) • x n - y n)) i =
            (2 : ℝ) • q n - p n := by
        simpa [diagonalPoint_apply] using
          congrArg (fun z : ProductSpace ↦ z i) hdiag_step'
      simp [Pi.add_apply, Pi.sub_apply]
      rw [hcoord]
      abel_nf

/-- The `x`-sequence of `(26.45)` is the Chapter 26 Douglas--Rachford primal sequence on the
product space for the diagonal normal cone and the family operator. -/
theorem x_eq_douglasRachfordPrimalSequence
    {A : Fin m → SetValuedOperator H H} {hA : ∀ i, Maximal IsMonotone (A i)}
    {lam : ℕ → ℝ} {γ : PosReal} {y0 : ProductSpace}
    {p q : ℕ → H} {x y : ℕ → ProductSpace}
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) :
    x =
      douglasRachfordPrimalSequence
        (Set.normalCone DiagonalSet)
        (familyOperator A)
        diagonalNormalCone_maximal
        (familyOperator_maximal_of_maximal A hA) γ lam y0 := by
  -- Rewrite the canonical primal sequence through the already identified Douglas--Rachford orbit.
  funext n
  calc
    x n = resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ (y n) := by
      symm
      exact hOrbit.familyOperator_resolvent_eq_backwardStep n
    _ =
        resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ
          (douglasRachfordIteration
            (Set.normalCone DiagonalSet)
            (familyOperator A)
            diagonalNormalCone_maximal
            (familyOperator_maximal_of_maximal A hA) γ lam y0 n) := by
              rw [hOrbit.y_eq_douglasRachfordIteration]
    _ =
        douglasRachfordPrimalSequence
          (Set.normalCone DiagonalSet)
          (familyOperator A)
          diagonalNormalCone_maximal
          (familyOperator_maximal_of_maximal A hA) γ lam y0 n := by
            rfl

end IsParallelSplittingOrbit

/-- Helper for Proposition 26.12: a fixed point of the product-space reflected-resolvent
composition has the same diagonal projection as its `familyOperator` resolvent shadow. -/
theorem diagonalStarProjection_eq_resolventLimit_of_fixedPoint
    (A : Fin m → SetValuedOperator H H) (hA : ∀ i, Maximal IsMonotone (A i))
    (γ : PosReal) {yFix : ProductSpace}
    (hyFix :
      yFix ∈ fixedPoints
        (reflectedResolventComposition
          (Set.normalCone DiagonalSet)
          (familyOperator A)
          diagonalNormalCone_maximal
          (familyOperator_maximal_of_maximal A hA) γ)) :
    diagonalSubmodule.starProjection yFix =
      resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ yFix := by
  let x : ProductSpace :=
    resolventMap (familyOperator A) (familyOperator_maximal_of_maximal A hA) γ yFix
  have hproj :
      diagonalSubmodule.starProjection ((2 : ℝ) • x - yFix) = x := by
    have hfix_eq :
        resolventMap (Set.normalCone DiagonalSet) diagonalNormalCone_maximal γ
          ((2 : ℝ) • x - yFix) = x := by
      -- Rewrite the fixed-point equation into the canonical resolvent equality.
      have hyFix' :=
        (mem_fixedPoints_reflectedResolventComposition_iff_resolventMap_eq
          (Set.normalCone DiagonalSet) (familyOperator A) diagonalNormalCone_maximal
          (familyOperator_maximal_of_maximal A hA) γ yFix).1 hyFix
      simpa [x] using hyFix'
    rw [IsParallelSplittingOrbit.diagonalNormalCone_resolvent_eq_starProjection
      (m := m) (H := H) (γ := γ)] at hfix_eq
    exact hfix_eq
  have hx_mem : x ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) := by
    -- The diagonal projection always lands in the diagonal submodule.
    rw [← hproj]
    exact diagonalSubmodule.starProjection_apply_mem ((2 : ℝ) • x - yFix)
  have hx_proj : diagonalSubmodule.starProjection x = x := by
    simpa using
      ((Submodule.starProjection_eq_self_iff).2 hx_mem :
        diagonalSubmodule.starProjection x = x)
  have hcore : (2 : ℝ) • x - diagonalSubmodule.starProjection yFix = x := by
    -- Apply linearity of `starProjection` to the already identified diagonal point.
    calc
      (2 : ℝ) • x - diagonalSubmodule.starProjection yFix
          = (2 : ℝ) • diagonalSubmodule.starProjection x -
              diagonalSubmodule.starProjection yFix := by rw [hx_proj]
      _ = diagonalSubmodule.starProjection ((2 : ℝ) • x - yFix) := by simp
      _ = x := hproj
  have hsum : x + x = x + diagonalSubmodule.starProjection yFix := by
    have hcore' : (2 : ℝ) • x = x + diagonalSubmodule.starProjection yFix :=
      sub_eq_iff_eq_add.mp hcore
    simpa [two_smul, add_assoc, add_left_comm, add_comm] using hcore'
  exact (add_left_cancel hsum).symm

/-- Proposition 26.12: let `m ≥ 2`, let `A : Fin m → SetValuedOperator H H` be maximally
monotone with `zer (∑ i, A i) ≠ ∅`, formalized as `((∑ i, A i).zeros).Nonempty`, let
`lam` take values in `[0, 2]` with `∑ lam n * (2 - lam n) = +∞`, let `γ ∈ ℝ_{++}`, and let
`p`, `x`, `q`, and `y` satisfy the parallel splitting recursion `(26.45)` from the initial family
`y0`, formalized by `IsParallelSplittingOrbit A hA lam γ y0 p q x y`. Then `(p n)` converges
weakly to a point of `zer (∑ i, A i)`, formalized as `(∑ i, A i).zeros`. The refined Lean
statement keeps the weaker positivity hypothesis `0 < m`, which is the only size condition used by
the product-space argument. -/
theorem parallelSplittingAlgorithm_average_tendsto_weakly_to_zeroSet
    (A : Fin m → SetValuedOperator H H) (hm : 0 < m)
    (hA : ∀ i, Maximal IsMonotone (A i))
    (hzero : ((∑ i, A i).zeros).Nonempty)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto
        (fun N ↦
          Finset.sum (Finset.range N)
            (fun n ↦ lam n * (2 - lam n)))
        atTop atTop)
    (γ : PosReal) (y0 : ProductSpace)
    (p q : ℕ → H) (x y : ℕ → ProductSpace)
    (hOrbit : IsParallelSplittingOrbit A hA lam γ y0 p q x y) :
    ∃ xLim ∈ (∑ i, A i).zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H xLim)) := by
  have hfamilyA : Maximal IsMonotone (familyOperator A) :=
    familyOperator_maximal_of_maximal A hA
  have hzeroDiag :
      ((N[DiagonalSet] + familyOperator A).zeros).Nonempty := by
    -- Transport a zero of `∑ i, A i` to the diagonal zero set of the product-space operator.
    rw [← diagonalPoint_image_zeros_sum_eq_zeros_normalCone_add_familyOperator A]
    rcases hzero with ⟨x0, hx0⟩
    exact ⟨diagonalPoint x0, ⟨x0, hx0, rfl⟩⟩
  have hzeroProd :
      (primal_inclusion_solution_set (Set.normalCone DiagonalSet) (familyOperator A)).Nonempty := by
    simpa [primal_inclusion_solution_set] using hzeroDiag
  obtain ⟨yFix, hyFix, hy_tendsto⟩ :=
    douglasRachfordAlgorithm_exists_fixedPoint_tendsto_weakly
      (A := Set.normalCone DiagonalSet) (B := familyOperator A)
      diagonalNormalCone_maximal hfamilyA lam γ y0 hzeroProd hlam hdiv
  have hy_tendsto' :
      Tendsto
        (fun n ↦ toWeakSpace ℝ ProductSpace (y n))
        atTop
        (𝓝 (toWeakSpace ℝ ProductSpace yFix)) := by
    -- Replace the canonical Chapter 26 orbit with the source recursion `(26.45)`.
    simpa [hOrbit.y_eq_douglasRachfordIteration] using hy_tendsto
  let proj : ProductSpace →L[ℝ] ProductSpace := diagonalSubmodule.starProjection
  have hproj_tendsto :
      Tendsto
        (fun n ↦ toWeakSpace ℝ ProductSpace (diagonalSubmodule.starProjection (y n)))
        atTop
        (𝓝 (toWeakSpace ℝ ProductSpace (diagonalSubmodule.starProjection yFix))) := by
    have hmap :
        Tendsto
          (fun n ↦ WeakSpace.map proj (toWeakSpace ℝ ProductSpace (y n)))
          atTop
          (𝓝 (WeakSpace.map proj (toWeakSpace ℝ ProductSpace yFix))) := by
      exact ((WeakSpace.map proj).continuous.tendsto (toWeakSpace ℝ ProductSpace yFix)).comp
        hy_tendsto'
    exact hmap
  have hstar_primal :
      diagonalSubmodule.starProjection yFix ∈
        primal_inclusion_solution_set (Set.normalCone DiagonalSet) (familyOperator A) := by
    rw [primal_inclusion_solution_set_eq_image_resolvent_fixedPoints_reflectedResolventComposition
      (Set.normalCone DiagonalSet) (familyOperator A) diagonalNormalCone_maximal hfamilyA γ]
    refine ⟨yFix, hyFix, ?_⟩
    exact (diagonalStarProjection_eq_resolventLimit_of_fixedPoint A hA γ hyFix).symm
  have hstar_zero :
      diagonalSubmodule.starProjection yFix ∈ (N[DiagonalSet] + familyOperator A).zeros := by
    simpa [primal_inclusion_solution_set] using hstar_primal
  rw [← diagonalPoint_image_zeros_sum_eq_zeros_normalCone_add_familyOperator A] at hstar_zero
  rcases hstar_zero with ⟨xLim, hxLim, hdiag_eq⟩
  have hproj_eq :
      (fun n ↦ diagonalSubmodule.starProjection (y n)) = fun n ↦ diagonalPoint (p n) := by
    funext n
    exact hOrbit.diagonal_starProjection_eq n
  have hweakDiag :
      Tendsto
        (fun n ↦ toWeakSpace ℝ ProductSpace (diagonalPoint (p n)))
        atTop
        (𝓝 (toWeakSpace ℝ ProductSpace (diagonalPoint xLim))) := by
    have hleft :
        (fun n ↦ toWeakSpace ℝ ProductSpace (diagonalSubmodule.starProjection (y n))) =
          fun n ↦ toWeakSpace ℝ ProductSpace (diagonalPoint (p n)) := by
      funext n
      rw [hOrbit.diagonal_starProjection_eq n]
    have hright :
        toWeakSpace ℝ ProductSpace (diagonalSubmodule.starProjection yFix) =
          toWeakSpace ℝ ProductSpace (diagonalPoint xLim) := by
      rw [← hdiag_eq]
    rw [hleft, hright] at hproj_tendsto
    exact hproj_tendsto
  let i0 : Fin m := ⟨0, hm⟩
  let eval0 : ProductSpace →L[ℝ] H := coordinateCLM i0
  have hmapCoord :
      Tendsto
        (fun n ↦ WeakSpace.map eval0 (toWeakSpace ℝ ProductSpace (diagonalPoint (p n))))
        atTop
        (𝓝 (WeakSpace.map eval0 (toWeakSpace ℝ ProductSpace (diagonalPoint xLim)))) := by
    exact ((WeakSpace.map eval0).continuous.tendsto
      (toWeakSpace ℝ ProductSpace (diagonalPoint xLim))).comp hweakDiag
  have hweak :
      Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H xLim)) := by
    have hmapCoord' :
        Tendsto
          (fun n ↦ toWeakSpace ℝ H (eval0 (diagonalPoint (p n))))
          atTop
          (𝓝 (toWeakSpace ℝ H (eval0 (diagonalPoint xLim)))) :=
      hmapCoord
    simpa [eval0] using hmapCoord'
  exact ⟨xLim, hxLim, hweak⟩

end

end SetValuedOperator
