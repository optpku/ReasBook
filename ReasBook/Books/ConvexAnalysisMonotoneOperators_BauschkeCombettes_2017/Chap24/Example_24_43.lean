/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_42

noncomputable section

namespace ERealFunction

/-- The `]-∞,+∞]`-valued function from equation `(24.80)`, equal to
`-sqrt (1 - ξ^2) - ξ^2 / 2` on `[-1,1]` and to `+∞` outside that interval. -/
def unitIntervalSqrtQuadratic : ℝ → Set.Ioi (⊥ : EReal) :=
  ι[Set.Icc (-1 : ℝ) 1] +
    (fun ξ : ℝ ↦ -(Real.sqrt (1 - ξ ^ 2)) - ξ ^ 2 / 2).toEReal

/-- On the source interval `[-1,1]`, `unitIntervalSqrtQuadratic` agrees with the real branch from
equation `(24.80)`. -/
@[simp] theorem unitIntervalSqrtQuadratic_apply_of_mem_Icc {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    (unitIntervalSqrtQuadratic ξ : EReal) =
      (-(Real.sqrt (1 - ξ ^ 2)) - ξ ^ 2 / 2 : ℝ) := by
  simp [unitIntervalSqrtQuadratic, hξ]

/-- Outside `[-1,1]`, `unitIntervalSqrtQuadratic` takes the value `+∞`. -/
@[simp] theorem unitIntervalSqrtQuadratic_apply_of_not_mem_Icc {ξ : ℝ}
    (hξ : ξ ∉ Set.Icc (-1 : ℝ) 1) :
    (unitIntervalSqrtQuadratic ξ : EReal) = ⊤ := by
  rw [unitIntervalSqrtQuadratic]
  have hbranch_ne_bot :
      (-((Real.sqrt (1 - ξ ^ 2) : ℝ) : EReal) - ((ξ ^ 2 / 2 : ℝ) : EReal)) ≠ ⊥ := by
    rw [← EReal.coe_neg, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have hindicator :
      ((ι[Set.Icc (-1 : ℝ) 1] ξ : Set.Ioi (⊥ : EReal)) : EReal) = ⊤ := by
    simp [indicator_apply, hξ]
  rw [add_apply, hindicator, Function.toEReal_apply]
  exact EReal.top_add_of_ne_bot hbranch_ne_bot

/-- A lower semicontinuous function that is given on a nonempty set by a convex real formula, and
that equals `⊤` outside that set, belongs to `Γ₀(E)`. -/
theorem mem_gammaZero_of_lowerSemicontinuous_of_convexOn_of_eq_top
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hne : C.Nonempty) {f : E → ℝ} (hconv : _root_.ConvexOn ℝ C f)
    {F : E → Set.Ioi (⊥ : EReal)} (hlsc : LowerSemicontinuous fun x ↦ (F x : EReal))
    (hin : ∀ x ∈ C, (F x : EReal) = (f x : EReal)) (hout : ∀ x ∉ C, (F x : EReal) = ⊤) :
    F ∈ Γ₀(E) := by
  have hdom : effectiveDomain F = C := by
    ext x
    rw [mem_effectiveDomain_iff]
    by_cases hx : x ∈ C
    · simp [hin x hx, hx]
    · simp [hout x hx, hx]
  rw [mem_gammaZero_iff, hdom]
  refine ⟨hlsc, hne, hdom.ge, fun x hx y hy a ha0 ha1 ↦ ?_⟩
  have ha1' : 0 ≤ 1 - a := by linarith
  have hz : a • x + (1 - a) • y ∈ C := hconv.1 hx hy ha0.le ha1' (by ring)
  have hle := hconv.2 hx hy ha0.le ha1' (by ring)
  rw [hin x hx, hin y hy, hin _ hz]
  exact_mod_cast hle

/-- A function that is given on a nonempty closed set by a continuous convex real formula, and that
equals `⊤` outside that set, belongs to `Γ₀(E)`. -/
theorem mem_gammaZero_of_continuousOn_of_convexOn_of_eq_top
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) {f : E → ℝ} (hcont : ContinuousOn f C)
    (hconv : _root_.ConvexOn ℝ C f) {F : E → Set.Ioi (⊥ : EReal)}
    (hin : ∀ x ∈ C, (F x : EReal) = (f x : EReal)) (hout : ∀ x ∉ C, (F x : EReal) = ⊤) :
    F ∈ Γ₀(E) := by
  refine mem_gammaZero_of_lowerSemicontinuous_of_convexOn_of_eq_top hne hconv ?_ hin hout
  -- Every real sublevel set is the part of the closed set `C` on which `f ≤ r`.
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r with
  | bot =>
    convert isClosed_empty
    ext x
    simpa using (F x).2.ne'
  | top => simp
  | coe r =>
    convert hcont.preimage_isClosed_of_isClosed hclosed (isClosed_Iic (a := r)) using 1
    ext x
    by_cases hx : x ∈ C
    · simp [hin x hx, hx]
    · simp [hout x hx, hx]

/-- Helper for Example 24.43: on `[-1,1]`, the real branch lies above its tangent line at every
interior point `p`. -/
private theorem sqrtQuadratic_supporting_line {p y : ℝ} (hp : p ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (-(Real.sqrt (1 - p ^ 2)) - p ^ 2 / 2) + (p / Real.sqrt (1 - p ^ 2) - p) * (y - p) ≤
      -(Real.sqrt (1 - y ^ 2)) - y ^ 2 / 2 := by
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hcpos := Real.sqrt_pos.2 hp2
  have hcsq := Real.sq_sqrt hp2.le
  have hssq := Real.sq_sqrt (show 0 ≤ 1 - y ^ 2 by nlinarith [hy.1, hy.2])
  have hc1 : Real.sqrt (1 - p ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg p])
  generalize Real.sqrt (1 - p ^ 2) = c at hcpos hcsq hc1 ⊢
  generalize Real.sqrt (1 - y ^ 2) = s at hssq ⊢
  -- `1 - p y - c s = ((y - p)² + (s - c)²) / 2`, and `c ≤ 1`.
  have hkey : (s + (y - p) ^ 2 / 2) * c ≤ 1 - p * y := by
    nlinarith [sq_nonneg (s - c), mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg (y - p))]
  have hdiv := (le_div_iff₀ hcpos).2 hkey
  have hslope : p / c * (y - p) = c - (1 - p * y) / c := by
    field_simp
    linarith
  rw [sub_mul, hslope]
  linarith

/-- A companion statement for Example 24.43: the function in `(24.80)` belongs to `Γ₀(ℝ)`. -/
theorem unitIntervalSqrtQuadratic_mem_gammaZero :
    unitIntervalSqrtQuadratic ∈ Γ₀(ℝ) := by
  refine mem_gammaZero_of_continuousOn_of_convexOn_of_eq_top (C := Set.Icc (-1 : ℝ) 1)
    (f := fun ξ : ℝ ↦ -(Real.sqrt (1 - ξ ^ 2)) - ξ ^ 2 / 2) ⟨0, by norm_num⟩ isClosed_Icc
    (Continuous.continuousOn (by fun_prop)) ?_
    (fun _ hx ↦ unitIntervalSqrtQuadratic_apply_of_mem_Icc hx)
    (fun _ hx ↦ unitIntervalSqrtQuadratic_apply_of_not_mem_Icc hx)
  refine convexOn_of_forall_mem_interior_exists_supporting_line (convex_Icc _ _) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  exact ⟨_, fun y hy ↦ sqrtQuadratic_supporting_line hz hy⟩

/-- Example 24.43: for every real `ξ`, the proximity operator of the function in `(24.80)` is
`ξ / sqrt (1 + ξ^2)`. -/
theorem prox_unitIntervalSqrtQuadratic_eq (ξ : ℝ) :
    Prox[unitIntervalSqrtQuadratic, unitIntervalSqrtQuadratic_mem_gammaZero] ξ =
      ξ / Real.sqrt (1 + ξ ^ 2) := by
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    unitIntervalSqrtQuadratic_mem_gammaZero ξ _).2 ?_
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hrpos := Real.sqrt_pos.2 hpos
  -- The candidate `p` is interior, and `p / √(1 - p²) = ξ`.
  have hsub : 1 - (ξ / Real.sqrt (1 + ξ ^ 2)) ^ 2 = (1 / Real.sqrt (1 + ξ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  have hsqrt : Real.sqrt (1 - (ξ / Real.sqrt (1 + ξ ^ 2)) ^ 2) = 1 / Real.sqrt (1 + ξ ^ 2) := by
    rw [hsub, Real.sqrt_sq (by positivity)]
  have hmem : ξ / Real.sqrt (1 + ξ ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one]
    have : 0 < (1 / Real.sqrt (1 + ξ ^ 2)) ^ 2 := by positivity
    linarith
  have hslope : ξ / Real.sqrt (1 + ξ ^ 2) /
      Real.sqrt (1 - (ξ / Real.sqrt (1 + ξ ^ 2)) ^ 2) = ξ := by
    rw [hsqrt]
    field_simp
  generalize ξ / Real.sqrt (1 + ξ ^ 2) = p at hmem hslope ⊢
  rw [mem_subdifferential_iff]
  intro y
  change ((inner ℝ (y - p) (ξ - p) : ℝ) : EReal) + (unitIntervalSqrtQuadratic p : EReal) ≤
    (unitIntervalSqrtQuadratic y : EReal)
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · have hline := sqrtQuadratic_supporting_line hmem hy
    rw [hslope] at hline
    rw [unitIntervalSqrtQuadratic_apply_of_mem_Icc hy,
      unitIntervalSqrtQuadratic_apply_of_mem_Icc (Set.Ioo_subset_Icc_self hmem), ← EReal.coe_add,
      EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial]
    linarith
  · rw [unitIntervalSqrtQuadratic_apply_of_not_mem_Icc hy]
    exact le_top

end ERealFunction
