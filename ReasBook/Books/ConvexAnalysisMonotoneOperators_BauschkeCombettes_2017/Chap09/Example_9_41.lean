/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_40
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Remark_9_37
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Example_9_35

open MeasureTheory
open Filter Set
open scoped BigOperators
open scoped Topology

universe u

namespace ERealFunction

attribute [local instance] Classical.propDecidable

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Helper for Example 9.41: nonnegative inputs all use the finite real entropy formula. -/
@[simp] theorem boltzmannEntropy_apply_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (boltzmannEntropy x : EReal) = ((x * Real.log x - x : ℝ) : EReal) := by
  -- Split the boundary case `x = 0` from the genuinely positive branch.
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    exact boltzmannEntropy_apply_of_pos hxpos

/-- Helper for Example 9.41: a finite sum of real `EReal` casts is the cast of the real sum. -/
theorem finset_sum_coe_real_entropy {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    s.sum (fun i => ((r i : ℝ) : EReal)) = ((((s.sum fun i => r i) : ℝ)) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      -- Peel off the distinguished summand and use the additive compatibility of `EReal` casts.
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

/-- Helper for Example 9.41: a finite sum of terms in `]-∞,+∞]` never reaches `-∞`. -/
private theorem finset_sum_ne_bot_of_forall_ne_bot_entropy
    {ι : Type*} (s : Finset ι) (g : ι → EReal) (hg : ∀ i ∈ s, g i ≠ ⊥) :
    s.sum g ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      -- Isolate the inserted summand and combine the non-`⊥` facts additively.
      rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
      constructor
      · exact hg i (Finset.mem_insert_self i s)
      · exact ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Helper for Example 9.41: one `+∞` summand forces the whole finite entropy sum to be `+∞`. -/
theorem finset_sum_eq_top_of_mem_eq_top_entropy
    {ι : Type*} (s : Finset ι) (a : ι → Set.Ioi (⊥ : EReal)) {i : ι}
    (hi : i ∈ s) (hai : (a i : EReal) = ⊤) :
    s.sum (fun j => (a j : EReal)) = ⊤ := by
  classical
  -- Isolate the `+∞` summand and then absorb the finite remainder into `⊤`.
  calc
    s.sum (fun j => (a j : EReal)) = (a i : EReal) + (s.erase i).sum (fun j => (a j : EReal)) := by
      symm
      exact Finset.add_sum_erase s (fun j ↦ (a j : EReal)) hi
    _ = ⊤ + (s.erase i).sum (fun j => (a j : EReal)) := by
      rw [hai]
    _ = ⊤ := by
      have hsum_ne_bot : (s.erase i).sum (fun j => (a j : EReal)) ≠ ⊥ :=
        finset_sum_ne_bot_of_forall_ne_bot_entropy (s.erase i) (fun j ↦ (a j : EReal))
          (fun j hj ↦ (a j).2.ne')
      simpa using EReal.top_add_of_ne_bot hsum_ne_bot

/-- Helper for Example 9.41: the canonical continuous linear equivalence from the coordinate model
`Fin N → ℝ` to the `lp` owner space used by the finite direct-sum theorem. -/
noncomputable def coordinate_to_lp_equiv (N : ℕ) : (Fin N → ℝ) ≃L[ℝ] lp (fun _ : Fin N ↦ ℝ) 2 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.trans
    ((lpPiLpₗᵢ (fun _ : Fin N ↦ ℝ) ℝ).symm.toContinuousLinearEquiv))

/-- Helper for Example 9.41: the bundled coordinate equivalence agrees with the unbundled map used
in `discreteEntropy`. -/
theorem coordinate_to_lp_equiv_eq_discrete_map (N : ℕ) (x : Fin N → ℝ) :
    coordinate_to_lp_equiv N x = Equiv.lpPiLp.symm (WithLp.toLp 2 x) := by
  -- Both maps are coordinatewise the identity from the Euclidean model to `lp`.
  ext i
  rfl

/-- The discrete entropy on `ℝ^N`, expressed on the canonical coordinate model `Fin N → ℝ`, as the
pullback of the chapter's finite direct-sum owner along the canonical `WithLp` equivalence. -/
noncomputable def discreteEntropy (N : ℕ) : (Fin N → ℝ) → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    directSumFunction (fun _ : Fin N ↦ boltzmannEntropy) (Equiv.lpPiLp.symm (WithLp.toLp 2 x))

/-- Coercing `discreteEntropy N` to `EReal` recovers the canonical coordinate sum of the scalar
entropy integrand `boltzmannEntropy`. -/
@[simp] theorem discreteEntropy_apply (N : ℕ) (x : Fin N → ℝ) :
    (discreteEntropy N x : EReal) = ∑ i, (boltzmannEntropy (x i) : EReal) := by
  let y : Fin N → ℝ :=
    ((Equiv.lpPiLp.symm (WithLp.toLp 2 x) : lp (fun _ : Fin N ↦ ℝ) 2) : Fin N → ℝ)
  have hy : y = x := by
    ext i
    rfl
  calc
    (discreteEntropy N x : EReal) = ∑ i, (boltzmannEntropy (y i) : EReal) := by
      simp [discreteEntropy, directSumFunction_apply, y]
    _ = ∑ i, (boltzmannEntropy (x i) : EReal) := by
      simp [hy]

-- Proof sketch: expand the canonical coordinate sum from `discreteEntropy_apply` with the branch
-- formulas for `boltzmannEntropy`. If every coordinate is nonnegative, each summand is finite and
-- the sum reduces to the real formula `∑ i, (x i log (x i) - x i)`. If some coordinate is
-- negative, the corresponding summand is `⊤`, so the whole sum is `⊤`.
/-- The coordinate-sum definition of `discreteEntropy` is equivalent to the textbook explicit
formula. -/
theorem discreteEntropy_eq_textbook_formula (N : ℕ) (x : Fin N → ℝ) :
    (discreteEntropy N x : EReal) =
      if ∀ i, 0 ≤ x i then
        ((((∑ i, (x i * Real.log (x i) - x i)) : ℝ)) : EReal)
      else
        ⊤ := by
  by_cases hnonneg : ∀ i, 0 ≤ x i
  · -- Every coordinate is finite, so rewrite each summand and collapse the casted finite sum.
    rw [if_pos hnonneg, discreteEntropy_apply]
    calc
      ∑ i, (boltzmannEntropy (x i) : EReal)
          = ∑ i, (((x i * Real.log (x i) - x i : ℝ) : EReal)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [boltzmannEntropy_apply_of_nonneg (hnonneg i)]
      _ = ((((∑ i, (x i * Real.log (x i) - x i)) : ℝ)) : EReal) := by
            simpa using finset_sum_coe_real_entropy (s := Finset.univ)
              (r := fun i : Fin N ↦ x i * Real.log (x i) - x i)
  · -- One negative coordinate gives a `⊤` summand, which forces the whole finite sum to be `⊤`.
    rw [if_neg hnonneg, discreteEntropy_apply]
    obtain ⟨i, hi_not_nonneg⟩ := not_forall.mp hnonneg
    have hi_neg : x i < 0 := lt_of_not_ge hi_not_nonneg
    have hi_univ : i ∈ (Finset.univ : Finset (Fin N)) := by
      simp
    exact finset_sum_eq_top_of_mem_eq_top_entropy (s := Finset.univ)
      (a := fun j : Fin N ↦ boltzmannEntropy (x j)) (hi := hi_univ)
      (hai := boltzmannEntropy_apply_of_neg hi_neg)

-- Proof sketch: Example 9.35 gives `boltzmannEntropy ∈ Γ₀(ℝ)`. Apply Proposition 9.40(i) to the
-- integrand `boltzmannEntropy`, using the finite-measure hypothesis as the left disjunct in the
-- proposition's assumption.
/-- Example 9.41: on a finite measure space, the integral functional induced by the entropy
integrand `t ↦ t \log t - t` on `[0,+∞)` belongs to `Γ₀(L²((Ω,\mathcal F,\mu); \mathbb R))`. -/
theorem boltzmannEntropy_integralFunctional_mem_gammaZero
    (hμ : μ Set.univ < ⊤) :
    integralFunctional μ boltzmannEntropy ∈ Γ₀(Ω →₂[μ] ℝ) := by
  -- Reuse Proposition 9.40 directly once the scalar `Γ₀` owner is available.
  simpa using integralFunctional_mem_gammaZero μ boltzmannEntropy
    boltzmannEntropy_mem_gammaZero (Or.inl hμ)

-- Proof sketch: a probability measure is finite, so specialize
-- `boltzmannEntropy_integralFunctional_mem_gammaZero` to the induced finite-measure hypothesis.
/-- For a probability measure, the entropy integral functional belongs to
`Γ₀(L²((Ω,\mathcal F,\mu); \mathbb R))`. -/
theorem boltzmannEntropy_integralFunctional_mem_gammaZero_of_isProbabilityMeasure
    [IsProbabilityMeasure μ] :
    integralFunctional μ boltzmannEntropy ∈ Γ₀(Ω →₂[μ] ℝ) := by
  -- A probability measure is finite, so the previous theorem applies immediately.
  apply boltzmannEntropy_integralFunctional_mem_gammaZero
  simp [MeasureTheory.measure_univ]

/-- Helper for Example 9.41: the finite direct-sum entropy owner pulled back to the coordinate
model still belongs to `Γ₀`. -/
theorem discreteEntropy_pullback_mem_gammaZero (N : ℕ) :
    (fun x : Fin N → ℝ =>
      directSumFunction (fun _ : Fin N => boltzmannEntropy) (coordinate_to_lp_equiv N x)) ∈
      Γ₀(Fin N → ℝ) := by
  -- First obtain the `Γ₀` owner on `lp`, then pull it back along the coordinate equivalence.
  exact mem_gammaZero_comp_continuousLinearEquiv
    (directSumFunction_mem_gammaZero_of_forall_mem_gammaZero
      (f := fun _ : Fin N ↦ boltzmannEntropy)
      (hf := fun _ ↦ boltzmannEntropy_mem_gammaZero))
    (coordinate_to_lp_equiv N)

-- Proof sketch: identify the canonical `Fin N → ℝ` model of `ℝ^N` with the `L²` space over the
-- finite counting measure on `Fin N`, and then specialize the entropy-integral result to this
-- finite discrete measure space.
/-- The discrete entropy on the canonical `Fin N → ℝ` model of `ℝ^N` belongs to `Γ₀(ℝ^N)`. -/
theorem discreteEntropy_mem_gammaZero (N : ℕ) :
    discreteEntropy N ∈ Γ₀(Fin N → ℝ) := by
  have hEq :
      discreteEntropy N =
        fun x : Fin N → ℝ =>
          directSumFunction (fun _ : Fin N ↦ boltzmannEntropy) (coordinate_to_lp_equiv N x) := by
    -- The two presentations use the same canonical coordinate map into the `lp` owner space.
    funext x
    apply Subtype.ext
    simp [discreteEntropy, coordinate_to_lp_equiv_eq_discrete_map]
  simpa [hEq] using discreteEntropy_pullback_mem_gammaZero N

end ERealFunction
