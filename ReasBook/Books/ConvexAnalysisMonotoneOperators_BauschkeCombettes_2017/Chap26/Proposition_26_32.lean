/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Proposition_8_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_30

open scoped InnerProductSpace Pointwise SetValuedOperator
open ContinuousLinearMap
open ERealFunction
open SetValuedOperator

universe u v

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax
attribute [local instance] ERealFunction.prod_pseudoMetricSpace_l2
attribute [local instance] ERealFunction.prod_normedAddCommGroup_l2
attribute [local instance] ERealFunction.prod_normedSpace_l2
attribute [local instance] ERealFunction.prod_completeSpace_l2
attribute [local instance] ERealFunction.prod_innerProductSpace_l2

namespace SetValuedOperator

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Translating the values of a maximally monotone operator by a constant vector preserves maximal
monotonicity. -/
theorem Maximal.addConst {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (z : H) :
    Maximal IsMonotone (A.addConst z) := by
  have hmem : ∀ y v : H, v ∈ A.addConst z y ↔ v - z ∈ A y := by
    intro y v
    rw [addConst_apply, Set.singleton_add, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [add_sub_cancel_left]
    · intro hv
      exact ⟨v - z, hv, add_sub_cancel z v⟩
  rw [maximal_iff_mem_iff] at hA ⊢
  intro x u
  rw [hmem, hA]
  constructor
  · intro h y v hv
    have hyv := h ((hmem y v).1 hv)
    rwa [sub_sub_sub_cancel_right] at hyv
  · intro h y v hv
    have hyv := h ((hmem y (v + z)).2 (by rwa [add_sub_cancel_right]))
    rwa [show u - (v + z) = u - z - v by abel] at hyv

omit [CompleteSpace H] in
/-- Translating the argument of a maximally monotone operator by a constant vector preserves maximal
monotonicity. -/
theorem Maximal.translate {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (r : H) :
    Maximal IsMonotone (A.translate r) := by
  rw [maximal_iff_mem_iff] at hA ⊢
  intro x u
  rw [translate_apply, hA]
  constructor
  · intro h y v hv
    have hyv := h (y := y - r) (v := v) hv
    rwa [sub_sub_sub_cancel_right] at hyv
  · intro h y v hv
    have hyv := h (y := y + r) (v := v) (by rwa [translate_apply, add_sub_cancel_right])
    rwa [show x - (y + r) = x - r - y by abel] at hyv

omit [InnerProductSpace ℝ H] [CompleteSpace H] [InnerProductSpace ℝ K] [CompleteSpace K] in
/-- Helper for Proposition 26.32: the Kuhn--Tucker operator is the product of two translated
operators. -/
private theorem composite_kuhn_tucker_operator_eq_prod
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K) :
    composite_kuhn_tucker_operator z A r B =
      SetValuedOperator.prod (A.addConst (-z)) (B⁻¹.addConst r) := by
  rw [composite_kuhn_tucker_operator_def]
  funext xv
  rw [SetValuedOperator.prod, addConst_apply, addConst_apply]

/-- Proposition 26.32 (1): in the setting of Problems 26.28 and 26.30, if `A` and `B` are
maximally monotone, then the Kuhn--Tucker product-space operator
`composite_kuhn_tucker_operator z A r B` is maximally monotone. -/
theorem composite_kuhn_tucker_operator_maximal
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B) :
    Maximal IsMonotone (composite_kuhn_tucker_operator z A r B) := by
  rw [composite_kuhn_tucker_operator_eq_prod]
  exact Maximal.prod (Maximal.addConst hA (-z)) (Maximal.addConst (Maximal.inverse hB) r)

end SetValuedOperator

namespace ContinuousLinearMap

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Proposition 26.32 (2): for the skew coupling operator
`skewCouplingMap L : H × K →L[ℝ] H × K`, the source identity `S^* = -S` holds. The source's
boundedness assertion is realized by the owner type `H × K →L[ℝ] H × K`. -/
theorem skewCouplingMap_adjoint_eq_neg
    (L : H →L[ℝ] K) :
    (skewCouplingMap L).adjoint = -(skewCouplingMap L) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  rintro ⟨x, v⟩ ⟨y, w⟩
  rw [neg_apply, inner_neg_left, skewCouplingMap_apply, skewCouplingMap_apply]
  change -(⟪L.adjoint v, y⟫_ℝ + ⟪-L x, w⟫_ℝ) = ⟪x, L.adjoint w⟫_ℝ + ⟪v, -L y⟫_ℝ
  rw [inner_neg_left, inner_neg_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Proposition 26.32: the `ℓ²` norm on the product in coordinates. -/
private theorem prod_l2_norm_eq (a : H) (b : K) :
    ‖((a, b) : H × K)‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, ← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b]
  rfl

/-- Proposition 26.32 (3): for the skew coupling operator from Problems 26.28 and 26.30, the
operator norm satisfies `‖skewCouplingMap L‖ = ‖L‖`. -/
theorem norm_skewCouplingMap
    (L : H →L[ℝ] K) :
    ‖skewCouplingMap L‖ = ‖L‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rintro ⟨x, v⟩
    rw [skewCouplingMap_apply, prod_l2_norm_eq, prod_l2_norm_eq, norm_neg]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    -- Both blocks are bounded by `‖L‖`.
    have hadj : ‖L.adjoint v‖ ≤ ‖L‖ * ‖v‖ :=
      (L.adjoint.le_opNorm v).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hadj 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
    rw [mul_pow] at h1 h2
    linarith
  · -- Restrict the skew map to vectors of the form `(x, 0)`.
    have h := (skewCouplingMap L).le_opNorm (x, 0)
    have hx : ‖((x, 0) : H × K)‖ = ‖x‖ := by
      rw [prod_l2_norm_eq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg x)]
    have hLx : ‖skewCouplingMap L (x, 0)‖ = ‖L x‖ := by
      rw [skewCouplingMap_apply, prod_l2_norm_eq, map_zero, norm_zero, zero_pow two_ne_zero,
        zero_add, norm_neg, Real.sqrt_sq (norm_nonneg _)]
    rwa [hx, hLx] at h

end ContinuousLinearMap

namespace SetValuedOperator

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Proposition 26.32 (4): in the setting of Problems 26.28 and 26.30, if `A` and `B` are
maximally monotone, then the Kuhn--Tucker operator sum
`composite_kuhn_tucker_operator z A r B + (skewCouplingMap L).toSetValuedOperator`
is maximally monotone. -/
theorem composite_kuhn_tucker_operator_add_skewCouplingMap_maximal
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B) :
    Maximal IsMonotone
      (composite_kuhn_tucker_operator z A r B +
        (skewCouplingMap L).toSetValuedOperator) := by
  have hM := (maximal_iff_mem_iff _).1 (composite_kuhn_tucker_operator_maximal z A r B hA hB)
  have hskew : ∀ p : H × K, ⟪p, skewCouplingMap L p⟫_ℝ = 0 := by
    rintro ⟨x, v⟩
    rw [skewCouplingMap_apply]
    change ⟪x, L.adjoint v⟫_ℝ + ⟪v, -L x⟫_ℝ = 0
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, add_neg_cancel]
  have hmem : ∀ a b : H × K,
      b ∈ (composite_kuhn_tucker_operator z A r B + (skewCouplingMap L).toSetValuedOperator) a ↔
        b - skewCouplingMap L a ∈ composite_kuhn_tucker_operator z A r B a := by
    intro a b
    rw [Pi.add_apply, show (skewCouplingMap L).toSetValuedOperator a =
      ({skewCouplingMap L a} : Set (H × K)) from Function.toSetValuedOperator_apply _ a,
      Set.add_singleton, Set.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rwa [add_sub_cancel_right]
    · intro hb
      exact ⟨_, hb, sub_add_cancel _ _⟩
  -- The skew part does not contribute to the monotonicity pairing.
  have hpairing : ∀ p q a c : H × K, ⟪p - a, q - skewCouplingMap L p - c⟫_ℝ =
      ⟪p - a, q - (c + skewCouplingMap L a)⟫_ℝ := by
    intro p q a c
    have h := hskew (p - a)
    rw [map_sub] at h
    rw [show q - skewCouplingMap L p - c = q - (c + skewCouplingMap L a) -
      (skewCouplingMap L p - skewCouplingMap L a) by abel, inner_sub_right, h, sub_zero]
  rw [maximal_iff_mem_iff]
  intro p q
  rw [hmem, hM]
  constructor
  · intro h a b hb
    have hab := h ((hmem a b).1 hb)
    rwa [hpairing, sub_add_cancel] at hab
  · intro h a c hc
    rw [hpairing]
    exact h ((hmem a _).2 (by rwa [add_sub_cancel_right]))

/-- Helper for Proposition 26.32: `p` is a resolvent value of `C` at `x` exactly when
`x - p ∈ C p`. -/
private theorem mem_resolvent_iff_sub_mem {E : Type*} [AddCommGroup E]
    (C : SetValuedOperator E E) (x p : E) : p ∈ J[C] x ↔ x - p ∈ C p := by
  rw [resolvent_def, mem_inverse_iff]
  change x ∈ (id : E → E).toSetValuedOperator p + C p ↔ _
  rw [Function.toSetValuedOperator_apply, id, Set.singleton_add, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [add_sub_cancel_left]
  · intro hx
    exact ⟨x - p, hx, add_sub_cancel p x⟩

/-- Proposition 26.32 (5): in the setting of Problems 26.28 and 26.30, for `γ ∈ ℝ_{++}` and
`(x, v) ∈ H × K`, the resolvent of
`M = composite_kuhn_tucker_operator z A r B` is given by the source formula
`J_{γM}(x, v) = (J_{γA}(x + γ z), v - γ (r + J_{γ⁻¹ B}(γ⁻¹ v - r)))`, realized on the canonical
set-valued surface `J[...]`. -/
theorem resolvent_composite_kuhn_tucker_operator_eq
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (γ : PosReal) (x : H) (v : K) :
    J[((γ : ℝ) • composite_kuhn_tucker_operator z A r B)] (x, v) =
      J[((γ : ℝ) • A)] (x + (γ : ℝ) • z) ×ˢ
        (({v} : Set K) -
          (γ : ℝ) •
            (({r} : Set K) +
              J[(((γ : ℝ)⁻¹) • B)] (((γ : ℝ)⁻¹) • v - r))) := by
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  ext ⟨p, q⟩
  rw [mem_resolvent_iff_sub_mem, Set.mem_prod, mem_resolvent_iff_sub_mem]
  change (x - p, v - q) ∈ (γ : ℝ) • composite_kuhn_tucker_operator z A r B (p, q) ↔
    x + (γ : ℝ) • z - p ∈ (γ : ℝ) • A p ∧ _
  rw [composite_kuhn_tucker_operator_apply, Set.singleton_add, Set.singleton_add,
    Set.singleton_sub, Set.singleton_add]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨a', ha', haa⟩, ⟨w, hw, hbb⟩⟩, hab⟩
    have haa' : -z + a' = a := haa
    have hbb' : r + w = b := hbb
    have h1 : (γ : ℝ) • (-z + a') = x - p := by
      rw [haa']
      exact congrArg Prod.fst hab
    have h2 : (γ : ℝ) • (r + w) = v - q := by
      rw [hbb']
      exact congrArg Prod.snd hab
    refine ⟨⟨a', ha', ?_⟩, (γ : ℝ) • (r + w), ⟨r + w, ⟨w, ?_, rfl⟩, rfl⟩, ?_⟩
    · change (γ : ℝ) • a' = _
      rw [show x + (γ : ℝ) • z - p = x - p + (γ : ℝ) • z by abel, ← h1, smul_add, smul_neg]
      abel
    · -- The point `w` is the resolvent value of `γ⁻¹ B`.
      rw [mem_resolvent_iff_sub_mem]
      refine ⟨q, hw, ?_⟩
      change (γ : ℝ)⁻¹ • q = _
      rw [show q = v - (γ : ℝ) • (r + w) by rw [h2]; abel, smul_sub, inv_smul_smul₀ hγ]
      abel
    · change v - (γ : ℝ) • (r + w) = q
      rw [h2]
      abel
  · rintro ⟨⟨a', ha', h1⟩, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hq⟩⟩
    rw [mem_resolvent_iff_sub_mem] at hw
    obtain ⟨q', hq', hqw⟩ := hw
    have h1' : (γ : ℝ) • a' = x + (γ : ℝ) • z - p := h1
    have hq2 : v - (γ : ℝ) • (r + w) = q := hq
    have hqw' : (γ : ℝ)⁻¹ • q' = (γ : ℝ)⁻¹ • v - r - w := hqw
    have hqq : q' = q := by
      rw [← hq2, ← smul_inv_smul₀ hγ q', hqw', smul_sub, smul_sub, smul_inv_smul₀ hγ, smul_add]
      abel
    have hw' : w ∈ B⁻¹ q := by
      rw [mem_inverse_iff, ← hqq]
      exact hq'
    refine ⟨(-z + a', r + w), ⟨⟨a', ha', rfl⟩, ⟨w, hw', rfl⟩⟩, Prod.ext ?_ ?_⟩
    · change (γ : ℝ) • (-z + a') = x - p
      rw [smul_add, h1', smul_neg]
      abel
    · change (γ : ℝ) • (r + w) = v - q
      rw [← hq2]
      abel

end SetValuedOperator
