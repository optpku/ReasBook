/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Corollary_20_28

open scoped InnerProductSpace Pointwise SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Set H}

omit [CompleteSpace H] in
/-- Helper for Proposition 21.5: membership in `closedConvexHull ℝ ({w} : Set H)` forces the
point to equal `w`. -/
private lemma eq_of_mem_closedConvexHull_singleton {r w : H}
    (hr : r ∈ closedConvexHull ℝ ({w} : Set H)) : r = w := by
  -- Collapse the closed convex hull of a singleton back to that singleton.
  have hr_mem : r ∈ ({w} : Set H) := by
    simpa [closedConvexHull_eq_closure_convexHull] using hr
  simpa using hr_mem

/-- Proposition 21.5 (2): if `C` is a nonempty compact subset of `H` and its farthest-point
operator `Φ[C]` is at most single-valued, then `C` is a singleton. -/
theorem exists_eq_singleton_of_chebyshevCenterActiveSet_isAtMostSingleValued
    (C : Set H) (hC_nonempty : C.Nonempty) (hCcompact : IsCompact C)
    (hsingle : (Φ[C]).IsAtMostSingleValued) :
    ∃ w : H, C = ({w} : Set H) := by
  -- Choose the unique minimizer of the Chebyshev-center objective.
  rcases existsUnique_mem_argmin_chebyshevCenterObjective
      hC_nonempty hCcompact.isBounded with ⟨r, hr_argmin, _⟩
  -- Rewrite argmin membership as membership in the closed convex hull of the active fiber.
  have hr_hull :
      r ∈ closedConvexHull ℝ (Φ[C] r) :=
    (mem_argmin_chebyshevCenterObjective_iff_mem_closedConvexHull_activeSet
      hC_nonempty hCcompact r).1 hr_argmin
  -- Compactness guarantees that the active fiber at `r` is nonempty.
  have hr_dom : r ∈ (Φ[C]).dom := by
    rw [dom_chebyshevCenterActiveSet_eq_univ hC_nonempty hCcompact]
    simp
  rcases (mem_dom_iff (Φ[C]) r).1 hr_dom with ⟨w, hwΦ⟩
  -- Single-valuedness collapses the fiber to a singleton, so the hull point must be the witness.
  have hΦ_singleton : Φ[C] r = ({w} : Set H) :=
    Set.Subsingleton.eq_singleton_of_mem (hsingle r) hwΦ
  have hr_eq_w : r = w := by
    apply eq_of_mem_closedConvexHull_singleton
    simpa [hΦ_singleton] using hr_hull
  have hrΦ : r ∈ Φ[C] r := by
    simpa [hr_eq_w] using hwΦ
  -- Turn active-set membership into the explicit maximizing property used to collapse `C`.
  have hrSpec : r ∈ C ∧ IsMaxOn (fun y ↦ (((‖r - y‖ ^ (2 : ℕ) : ℝ) : EReal))) C r := by
    exact hrΦ
  rcases hrSpec with ⟨hrC, hrMax⟩
  refine ⟨r, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hrC)⟩
  intro y hy
  -- Compare the squared distance at `y` with the maximizing value at `r`.
  have hyE :
      (((‖r - y‖ ^ (2 : ℕ) : ℝ) : EReal)) ≤ (((‖r - r‖ ^ (2 : ℕ) : ℝ) : EReal)) :=
    (isMaxOn_iff.mp hrMax) y hy
  have hySq_le : ‖r - y‖ ^ (2 : ℕ) ≤ 0 := by
    have hySq_le' : ‖r - y‖ ^ (2 : ℕ) ≤ ‖r - r‖ ^ (2 : ℕ) := by
      exact_mod_cast hyE
    simpa using hySq_le'
  have hySq : ‖r - y‖ ^ (2 : ℕ) = 0 :=
    le_antisymm hySq_le (sq_nonneg ‖r - y‖)
  have hry : r = y :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hySq))
  exact Set.mem_singleton_iff.mpr hry.symm

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Proposition 21.5: if `C = ({w} : Set H)`, then `-Φ[C]` is the constant
singleton-valued operator with value `-w`. -/
private theorem neg_chebyshevCenterActiveSet_eq_constant_of_eq_singleton
    (C : Set H) (w : H) (hC_eq : C = ({w} : Set H)) :
    -Φ[C] = (fun _ : H ↦ -w).toSetValuedOperator := by
  have hC_nonempty : C.Nonempty := by
    rw [hC_eq]
    simp
  ext x u
  constructor
  · intro hu
    -- Translate membership in the negated operator back to the original active set.
    have huΦ : -u ∈ Φ[C] x := by
      simpa using hu
    have huSpec : -u ∈ C ∧
        IsMaxOn (fun y ↦ (((‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal))) C (-u) := by
      exact huΦ
    have huw : -u = w := by
      simpa [hC_eq] using huSpec.1
    have hu_eq : u = -w := by
      simpa using congrArg Neg.neg huw
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff]
    exact hu_eq
  · intro hu
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hu
    subst u
    -- On a singleton set, the unique point is automatically a maximizer.
    have hmax :
        IsMaxOn (fun y ↦ (((‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal))) ({w} : Set H) w := by
      rw [isMaxOn_iff]
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      simp
    have hwSpec : w ∈ C ∧
        IsMaxOn (fun y ↦ (((‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal))) C w := by
      refine ⟨?_, ?_⟩
      · simp [hC_eq]
      · simpa [hC_eq] using hmax
    have hwΦ : w ∈ Φ[C] x := by
      exact hwSpec
    simpa using hwΦ

/-- Proposition 21.5 (1): if `C` is a nonempty compact subset of `H` and its farthest-point
operator `Φ[C]` is at most single-valued, then `-Φ[C]` is maximally monotone. -/
theorem neg_chebyshevCenterActiveSet_isMaximallyMonotone_of_isAtMostSingleValued
    (C : Set H) (hC_nonempty : C.Nonempty) (hCcompact : IsCompact C)
    (hsingle : (Φ[C]).IsAtMostSingleValued) :
    Maximal IsMonotone (-Φ[C]) := by
  -- First collapse `C` to a singleton.
  rcases exists_eq_singleton_of_chebyshevCenterActiveSet_isAtMostSingleValued
      C hC_nonempty hCcompact hsingle with ⟨w, hC_eq⟩
  -- Package the singleton rewrite as a separate operator-level bridge.
  have hneg : -Φ[C] = (fun _ : H ↦ -w).toSetValuedOperator :=
    neg_chebyshevCenterActiveSet_eq_constant_of_eq_singleton C w hC_eq
  -- The constant singleton-valued operator is monotone by direct graph inspection.
  have hmono : (fun _ : H ↦ -w).toSetValuedOperator.IsMonotone := by
    rw [SetValuedOperator.isMonotone_iff]
    intro x u y v hu hv
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hu hv
    subst u
    subst v
    simp
  -- Corollary 20.28 upgrades continuous monotone single-valued operators to maximal monotone.
  simpa [hneg] using
    Function.toSetValuedOperator_isMaximallyMonotone_of_monotone_continuous
      (fun _ ↦ -w) hmono continuous_const

end SetValuedOperator
