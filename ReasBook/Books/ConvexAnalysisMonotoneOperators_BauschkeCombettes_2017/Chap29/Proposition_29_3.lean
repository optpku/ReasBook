/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_11

open scoped BigOperators InnerProductSpace

noncomputable section

universe u v

section DirectSumSet

variable {I : Type v}
variable {K : I → Type u}
variable [∀ i, NormedAddCommGroup (K i)]

/-- The Cartesian product `∏ᵢ Cᵢ` viewed as a subset of the finite Hilbert direct sum `lp K 2`. -/
def directSumSet (C : ∀ i, Set (K i)) : Set (lp K 2) :=
  {x | ∀ i, x i ∈ C i}

/-- Membership in `directSumSet C` is exactly coordinatewise membership in the family `C`. -/
@[simp] theorem mem_directSumSet_iff
    (C : ∀ i, Set (K i)) (x : lp K 2) :
    x ∈ directSumSet C ↔ ∀ i, x i ∈ C i :=
  Iff.rfl

/-- `directSumSet C` is the pullback of the canonical product set `Set.pi Set.univ C` along the
coercion `lp K 2 → ∀ i, K i`. -/
theorem directSumSet_eq_preimage_pi
    (C : ∀ i, Set (K i)) :
    directSumSet C =
      (fun x : lp K 2 ↦ (x : ∀ i, K i)) ⁻¹' Set.pi Set.univ C := by
  ext x
  simp [directSumSet, Set.pi]

/-- The Cartesian product `∏ᵢ Cᵢ` is nonempty when each factor `Cᵢ` is nonempty. -/
theorem directSumSet_nonempty
    [Finite I]
    (C : ∀ i, Set (K i))
    (hC_nonempty : ∀ i, (C i).Nonempty) :
    (directSumSet C).Nonempty := by
  classical
  choose x hx using hC_nonempty
  exact ⟨⟨x, Memℓp.all x⟩, hx⟩

/-- The Cartesian product `∏ᵢ Cᵢ` is closed in `lp K 2` when each factor `Cᵢ` is closed. -/
theorem directSumSet_isClosed
    (C : ∀ i, Set (K i))
    (hC_closed : ∀ i, IsClosed (C i)) :
    IsClosed (directSumSet C) := by
  have hclosed :
      IsClosed (⋂ i : I, {x : lp K 2 | x i ∈ C i}) := by
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous fun x : lp K 2 ↦ x i := by
      exact (continuous_apply i).comp lp.uniformContinuous_coe.continuous
    exact (hC_closed i).preimage hcont
  convert hclosed using 1
  ext x
  simp [directSumSet]

section Convex

variable [∀ i, InnerProductSpace ℝ (K i)]

/-- The Cartesian product `∏ᵢ Cᵢ` is convex in `lp K 2` when each factor `Cᵢ` is convex. -/
theorem directSumSet_convex
    (C : ∀ i, Set (K i))
    (hC_convex : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (directSumSet C) := by
  intro x hx y hy a b ha hb hab i
  simpa using hC_convex i (hx i) (hy i) ha hb hab

end Convex

end DirectSumSet

section IndicatorFamily

variable {I : Type v}
variable {K : I → Type u}
variable [∀ i, NormedAddCommGroup (K i)]
variable [∀ i, InnerProductSpace ℝ (K i)]

/-- The coordinate indicators of a nonempty closed convex family `Cᵢ` belong to `Γ₀(K i)`. -/
theorem indicatorFamily_mem_gammaZero
    (C : ∀ i, Set (K i))
    (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) :
    ∀ i, ι[C i] ∈ Γ₀(K i) :=
  fun i ↦ indicator_mem_gammaZero_of_nonempty_isClosed_convex
    (hC_nonempty i) (hC_closed i) (hC_convex i)

end IndicatorFamily

section DirectSumSetChebyshev

variable {I : Type v} [Finite I]
variable {K : I → Type u}
variable [∀ i, NormedAddCommGroup (K i)]
variable [∀ i, InnerProductSpace ℝ (K i)]
variable [∀ i, CompleteSpace (K i)]

/-- The Cartesian product `directSumSet C` of a finite family of nonempty closed convex sets is
Chebyshev. -/
theorem directSumSet_isChebyshev
    (C : ∀ i, Set (K i))
    (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) :
    IsChebyshev (directSumSet C) := by
  exact isChebyshev_of_nonempty_isClosed_convex
    (directSumSet_nonempty C hC_nonempty)
    (directSumSet_isClosed C hC_closed)
    (directSumSet_convex C hC_convex)

end DirectSumSetChebyshev

section Proposition293

variable {I : Type v} [Fintype I]
variable {K : I → Type u}
variable [∀ i, NormedAddCommGroup (K i)]
variable [∀ i, InnerProductSpace ℝ (K i)]
variable [∀ i, CompleteSpace (K i)]

/-- The coordinatewise metric projection onto a finite family of nonempty closed convex sets,
realized by projecting each coordinate separately. -/
abbrev coordinatewiseProjectionPoint
    (C : ∀ i, Set (K i))
    (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) :
    lp K 2 → lp K 2 :=
  ERealFunction.directSumCoordinatewiseProx
    (fun i ↦ ι[C i])
    (indicatorFamily_mem_gammaZero C hC_nonempty hC_closed hC_convex)

/-- Evaluating `coordinatewiseProjectionPoint C` at `i` returns the projection onto `Cᵢ`. -/
@[simp] theorem coordinatewiseProjectionPoint_apply
    (C : ∀ i, Set (K i))
    (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i))
    (x : lp K 2) (i : I) :
    coordinatewiseProjectionPoint C hC_nonempty hC_closed hC_convex x i =
      Prox[ι[C i],
        indicator_mem_gammaZero_of_nonempty_isClosed_convex
          (hC_nonempty i) (hC_closed i) (hC_convex i)] (x i) := by
  rfl

variable (C : ∀ i, Set (K i))
variable (hC_nonempty : ∀ i, (C i).Nonempty)
variable (hC_closed : ∀ i, IsClosed (C i))
variable (hC_convex : ∀ i, Convex ℝ (C i))

omit [Fintype I] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)] in
/-- Helper for Proposition 29.3: if one coordinate misses its factor set on a finite index set,
the corresponding finite sum of coordinate indicators is `⊤`. -/
private theorem finsetSum_indicatorFamily_eq_top_of_exists_not_mem
    (s : Finset I) (x : lp K 2) (h : ∃ i ∈ s, x i ∉ C i) :
    (∑ i ∈ s, ((ι[C i]) (x i) : EReal)) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rcases h with ⟨i, hi, _⟩
      simp at hi
  | @insert i s hi ih =>
      rcases h with ⟨j, hj, hjC⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · have hs_ne_bot : (∑ j ∈ s, ((ι[C j]) (x j) : EReal)) ≠ ⊥ := by
          intro hs_bot
          rcases (WithBot.sum_eq_bot_iff).1 hs_bot with ⟨k, hk, hk_bot⟩
          have hk_ne_bot : ((ι[C k]) (x k) : EReal) ≠ ⊥ := by
            by_cases hxk : x k ∈ C k <;> simp [ERealFunction.indicator_apply, hxk]
          exact hk_ne_bot hk_bot
        have hj_top : ((ι[C j]) (x j) : EReal) = ⊤ := by
          simpa [ERealFunction.indicator_apply] using hjC
        rw [Finset.sum_insert hi, hj_top]
        exact EReal.top_add_of_ne_bot hs_ne_bot
      · have hs_top : (∑ j ∈ s, ((ι[C j]) (x j) : EReal)) = ⊤ :=
          ih ⟨j, hj', hjC⟩
        have hi_ne_bot : ((ι[C i]) (x i) : EReal) ≠ ⊥ := by
          by_cases hxi : x i ∈ C i <;> simp [ERealFunction.indicator_apply, hxi]
        rw [Finset.sum_insert hi, hs_top]
        exact EReal.add_top_of_ne_bot hi_ne_bot

omit [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)] in
/-- Helper for Proposition 29.3: the direct sum of the coordinate indicators is the indicator of
`directSumSet C`. -/
private theorem directSumFunction_indicatorFamily_eq_indicator_directSumSet
    (x : lp K 2) :
    (ERealFunction.directSumFunction (fun i ↦ ι[C i]) x : EReal) =
      (ι[directSumSet C] x : EReal) := by
  by_cases hx : x ∈ directSumSet C
  · have hxC : ∀ i, x i ∈ C i := (mem_directSumSet_iff C x).1 hx
    rw [ERealFunction.directSumFunction_apply]
    simp [ERealFunction.indicator_apply, hx, hxC]
  · have hxC : ∃ i, x i ∉ C i := by
      simpa [mem_directSumSet_iff] using hx
    have hsum_top :
        (∑ i, ((ι[C i]) (x i) : EReal)) = ⊤ :=
      finsetSum_indicatorFamily_eq_top_of_exists_not_mem
        (C := C) (s := Finset.univ) x (by simpa using hxC)
    rw [ERealFunction.directSumFunction_apply]
    simpa [ERealFunction.indicator_apply, hx] using hsum_top

/-- Proposition 29.3: let `(K i)ᵢ` be a finite family of real Hilbert spaces, let `C i` be a
nonempty closed convex subset of `K i` for each `i`, and let `x : lp K 2`. Then the metric
projection onto the Cartesian product `∏ᵢ Cᵢ` acts coordinatewise:
`P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x =
  (P[Cᵢ] (xᵢ))ᵢ`. -/
theorem projectionPoint_directSumSet_eq_coordinatewiseProjectionPoint
    (x : lp K 2) :
    P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x =
      coordinatewiseProjectionPoint C hC_nonempty hC_closed hC_convex x := by
  let f : ∀ i, K i → Set.Ioi (⊥ : EReal) := fun i ↦ ι[C i]
  let hDirectSum_nonempty := directSumSet_nonempty C hC_nonempty
  let hDirectSum_closed := directSumSet_isClosed C hC_closed
  let hDirectSum_convex := directSumSet_convex C hC_convex
  let hDirectSum_unique :
      ERealFunction.HasUniqueProxPoint (ι[directSumSet C]) :=
    ERealFunction.hasUniqueProxPoint_indicator_of_nonempty_isClosed_convex
      hDirectSum_nonempty hDirectSum_closed hDirectSum_convex
  have hf : ∀ i, f i ∈ Γ₀(K i) :=
    indicatorFamily_mem_gammaZero C hC_nonempty hC_closed hC_convex
  have hDirectSum_fun :
      ERealFunction.directSumFunction f = ι[directSumSet C] := by
    funext y
    apply Subtype.ext
    simpa [f] using
      directSumFunction_indicatorFamily_eq_indicator_directSumSet
        (C := C) (x := y)
  have hProjection_isProx :
      ERealFunction.IsProxPoint (ι[directSumSet C]) x
        (P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x) := by
    change
      P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x ∈
        ERealFunction.proximalPoints (ι[directSumSet C]) x
    rw [ERealFunction.proximalPoints_indicator_eq_setValuedProjector hDirectSum_nonempty]
    exact projectionPoint_mem_setValuedProjector
      (directSumSet C)
      (directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex)
      x
  have hDirectSum_prox_eq :
      ERealFunction.proximityOperator (ERealFunction.directSumFunction f)
          (ERealFunction.hasUniqueProxPoint_of_mem_gammaZero
            (ERealFunction.directSumFunction f)
            (ERealFunction.directSumFunction_mem_gammaZero_of_forall_mem_gammaZero f hf))
          x =
        ERealFunction.directSumCoordinatewiseProx f hf x :=
    ERealFunction.prox_directSumFunction_eq_directSumCoordinatewiseProx f hf x
  have hCoordinatewise_isProx_directSum :
      ERealFunction.IsProxPoint
        (ERealFunction.directSumFunction f) x
        (ERealFunction.directSumCoordinatewiseProx f hf x) := by
    rw [← hDirectSum_prox_eq]
    exact ERealFunction.proximityOperator_isProxPoint
      (ERealFunction.directSumFunction f)
      (ERealFunction.hasUniqueProxPoint_of_mem_gammaZero
        (ERealFunction.directSumFunction f)
        (ERealFunction.directSumFunction_mem_gammaZero_of_forall_mem_gammaZero f hf))
      x
  have hCoordinatewise_isProx :
      ERealFunction.IsProxPoint (ι[directSumSet C]) x
        (ERealFunction.directSumCoordinatewiseProx f hf x) := by
    simpa [hDirectSum_fun] using hCoordinatewise_isProx_directSum
  have hProjection_eq_directSumProx :
      P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x =
        ERealFunction.directSumCoordinatewiseProx f hf x := by
    calc
      P[directSumSet C, directSumSet_isChebyshev C hC_nonempty hC_closed hC_convex] x
          = ERealFunction.proximityOperator (ι[directSumSet C]) hDirectSum_unique x := by
              exact ERealFunction.eq_proximityOperator_of_isProxPoint
                (ι[directSumSet C]) hDirectSum_unique hProjection_isProx
      _ = ERealFunction.directSumCoordinatewiseProx f hf x := by
            symm
            exact ERealFunction.eq_proximityOperator_of_isProxPoint
              (ι[directSumSet C]) hDirectSum_unique hCoordinatewise_isProx
  simpa [coordinatewiseProjectionPoint, f, hf] using hProjection_eq_directSumProx

end Proposition293

end
