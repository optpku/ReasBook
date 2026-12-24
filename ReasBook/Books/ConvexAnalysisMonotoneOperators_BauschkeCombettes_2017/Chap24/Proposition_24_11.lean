/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Remark_9_37
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_1

open scoped ERealFunction InnerProductSpace

noncomputable section

universe u v

namespace ERealFunction

section Proposition2411

variable {I : Type v} [Fintype I]
variable {K : I → Type u}
variable [∀ i, NormedAddCommGroup (K i)]
variable [∀ i, InnerProductSpace ℝ (K i)]
variable [∀ i, CompleteSpace (K i)]

/-- The coordinatewise proximal vector on the finite Hilbert direct sum `lp K 2` attached to a
family `fᵢ ∈ Γ₀(K i)`. -/
def directSumCoordinatewiseProx
    (f : ∀ i, K i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(K i)) :
    lp K 2 → lp K 2 :=
  fun x ↦ ⟨fun i ↦ Prox[f i, hf i] (x i), Memℓp.all _⟩

/-- Evaluating the `i`th coordinate of `directSumCoordinatewiseProx f hf x` returns
`Prox[fᵢ, hfᵢ] (xᵢ)`. -/
@[simp] theorem directSumCoordinatewiseProx_apply
    (f : ∀ i, K i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(K i))
    (x : lp K 2) (i : I) :
    directSumCoordinatewiseProx f hf x i = Prox[f i, hf i] (x i) :=
  rfl

/-- Helper for Proposition 24.11: a finite sum of real-cast `EReal` values is the cast of the
corresponding real sum. -/
private theorem finsetSum_coeReal (s : Finset I) (r : I → ℝ) :
    (∑ i ∈ s, (r i : EReal)) = ((∑ i ∈ s, r i : ℝ) : EReal) := by
  classical
  -- Induct over the finite set and combine the new real term with the induction hypothesis.
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

/-- Helper for Proposition 24.11: each coordinate residual of the direct-sum proximal candidate is
a subgradient of the corresponding coordinate function. -/
private theorem coordinatewiseProxResidual_mem_subdifferential
    (f : ∀ i, K i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(K i))
    (x : lp K 2) (i : I) :
    x i - directSumCoordinatewiseProx f hf x i ∈
      (∂ (f i)) (directSumCoordinatewiseProx f hf x i) := by
  -- Unfold the chosen coordinate and apply the one-variable proximal characterization.
  simpa [directSumCoordinatewiseProx_apply] using
    (eq_proximityOperator_iff_sub_mem_subdifferential' (f i) (hf i)).1 rfl

/-- Helper for Proposition 24.11: the sum of coordinate inner products on `lp K 2` is the ambient
inner product. -/
private theorem erealFinsetSum_coordinateInner_eq_lpInner
    (x y u : lp K 2) :
    (∑ i, ((⟪y i - x i, u i⟫_ℝ : ℝ) : EReal)) =
      ((⟪y - x, u⟫_ℝ : ℝ) : EReal) := by
  have hinner_real :
      (∑ i, ⟪y i - x i, u i⟫_ℝ : ℝ) = ⟪y - x, u⟫_ℝ := by
    calc
      (∑ i, ⟪y i - x i, u i⟫_ℝ : ℝ) = ∑ i, ⟪(y - x) i, u i⟫_ℝ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [show (y - x) i = y i - x i by rfl]
      _ = ⟪y - x, u⟫_ℝ := by
        calc
          ∑ i, ⟪(y - x) i, u i⟫_ℝ
              = ∑ i, ⟪(lpPiLpₗᵢ K ℝ (y - x)) i, (lpPiLpₗᵢ K ℝ u) i⟫_ℝ := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  rw [show (y - x) i = y i - x i by rfl]
                  simp [coe_lpPiLpₗᵢ]
          _ = ⟪lpPiLpₗᵢ K ℝ (y - x), lpPiLpₗᵢ K ℝ u⟫_ℝ := by
                symm
                rw [PiLp.inner_apply]
          _ = ⟪y - x, u⟫_ℝ := by
                simpa using (lpPiLpₗᵢ K ℝ).inner_map_map (y - x) u
  -- Convert the real identity to the `EReal`-valued sum used by `mem_subdifferential_iff`.
  calc
    (∑ i, ((⟪y i - x i, u i⟫_ℝ : ℝ) : EReal))
        = ((∑ i, ⟪y i - x i, u i⟫_ℝ : ℝ) : EReal) := by
            simpa using
              (finsetSum_coeReal (s := (Finset.univ : Finset I))
                (r := fun i ↦ ⟪y i - x i, u i⟫_ℝ))
    _ = ((⟪y - x, u⟫_ℝ : ℝ) : EReal) := by
          exact congrArg (fun r : ℝ ↦ (r : EReal)) hinner_real

/-- Helper for Proposition 24.11: the residual of the coordinatewise proximal vector is a
subgradient of the direct-sum function at that vector. -/
private theorem directSumCoordinatewiseResidual_mem_subdifferential
    (f : ∀ i, K i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(K i))
    (x : lp K 2) :
    x - directSumCoordinatewiseProx f hf x ∈
      (∂ (directSumFunction f)) (directSumCoordinatewiseProx f hf x) := by
  let p := directSumCoordinatewiseProx f hf x
  -- Prove the global subgradient inequality by summing the coordinate inequalities.
  refine (mem_subdifferential_iff (f := directSumFunction f) (x := p) (u := x - p)).2 ?_
  intro y
  have hsum :
      ∑ i, (((⟪y i - p i, x i - p i⟫_ℝ : ℝ) : EReal) + (f i (p i) : EReal)) ≤
        ∑ i, (f i (y i) : EReal) := by
    exact Finset.sum_le_sum fun i hi ↦
      (mem_subdifferential_iff (f := f i) (x := p i) (u := x i - p i)).1
        (coordinatewiseProxResidual_mem_subdifferential f hf x i) (y i)
  have hglobal :
      ((⟪y - p, x - p⟫_ℝ : EReal) + ((directSumFunction f p : EReal))) ≤
        ((directSumFunction f y : EReal)) := by
    -- Normalize the direct-sum values and the ambient inner product to the same finite sum.
    rw [directSumFunction_apply, directSumFunction_apply,
      ← erealFinsetSum_coordinateInner_eq_lpInner (x := p) (y := y) (u := x - p),
      ← Finset.sum_add_distrib]
    exact hsum
  exact hglobal

/-- Proposition 24.11: for a finite family of real Hilbert spaces `K i`, if
`f = ⨁ i, fᵢ` is the finite direct sum of functions `fᵢ ∈ Γ₀(K i)`, then the proximity operator of
`f` acts coordinatewise:
`Prox_f x = (Prox_{fᵢ}(xᵢ))ᵢ`. -/
theorem prox_directSumFunction_eq_directSumCoordinatewiseProx
    (f : ∀ i, K i → Set.Ioi (⊥ : EReal))
    (hf : ∀ i, f i ∈ Γ₀(K i))
    (x : lp K 2) :
    Prox[directSumFunction f, directSumFunction_mem_gammaZero_of_forall_mem_gammaZero f hf] x =
      directSumCoordinatewiseProx f hf x := by
  -- Avoid the broken Chapter 16 direct-sum subdifferential import and prove
  -- only the specialized residual inclusion needed for this proximal point.
  symm
  apply (eq_proximityOperator_iff_sub_mem_subdifferential'
    (directSumFunction f) (directSumFunction_mem_gammaZero_of_forall_mem_gammaZero f hf)).2
  exact directSumCoordinatewiseResidual_mem_subdifferential f hf x

end Proposition2411

end ERealFunction
