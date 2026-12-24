/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_46
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Proposition_8_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Corollary_9_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_26
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator

open Filter
open scoped ERealFunction InnerProductSpace Topology

noncomputable section

universe u

namespace ERealFunction

variable {I : Type u}

local notation "ell2" => lp (fun _ : I ↦ ℝ) 2

/-- Helper for Proposition 24.12: the arbitrary-index Hilbert sum of coordinate values in
`]-∞,+∞]` still lies in `]-∞,+∞]`. -/
theorem hilbertSum_value_mem_Ioi_bot
    (φ : I → ℝ → Set.Ioi (⊥ : EReal)) (x : ell2) :
    (⨁ i, fun xi ↦ (φ i xi : EReal)) x ∈ Set.Ioi (⊥ : EReal) := by
  rw [Set.mem_Ioi, bot_lt_iff_ne_bot]
  by_cases hI : Finite I
  · -- A finite sum of values above `⊥` is above `⊥`.
    rw [hilbertSumFunction_apply_of_finite]
    exact Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
      EReal.zero_ne_bot fun i _ ↦ (φ i (x i)).2.ne'
  · -- The supremum of the finite partial sums is at least the empty sum `0`.
    haveI : Infinite I := not_finite_iff_infinite.1 hI
    rw [hilbertSumFunction_apply_of_infinite]
    refine (EReal.bot_lt_zero.trans_le ?_).ne'
    exact le_sSup ⟨∅, Finset.sum_empty⟩

/-- The Hilbert-sum penalty `x ↦ ⨁ i, φᵢ(xᵢ)` on `ℓ²(I)` attached to a family
`φ : I → (ℝ → ]-∞,+∞])`. -/
def hilbertSum
    (φ : I → ℝ → Set.Ioi (⊥ : EReal)) :
    ell2 → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    ⟨(⨁ i, fun xi ↦ (φ i xi : EReal)) x, hilbertSum_value_mem_Ioi_bot φ x⟩

/-- Evaluating `hilbertSum φ` gives the textbook Hilbert-sum formula `⨁ i, φᵢ(xᵢ)`. -/
@[simp] theorem hilbertSum_apply
    (φ : I → ℝ → Set.Ioi (⊥ : EReal)) (x : ell2) :
    (hilbertSum φ x : EReal) = (⨁ i, fun xi ↦ (φ i xi : EReal)) x :=
  rfl

/-- The `EReal` coercion of the packaged Hilbert-sum bridge is the canonical owner
`hilbertSumFunction`. -/
@[simp] theorem hilbertSum_asEReal
    (φ : I → ℝ → Set.Ioi (⊥ : EReal)) :
    (hilbertSum φ).asEReal = (⨁ i, fun xi ↦ (φ i xi : EReal)) :=
  rfl

variable (φ : I → ℝ → Set.Ioi (⊥ : EReal))

section Scalars

/-- Helper for Proposition 24.12: adding two subgradient-type inequalities whose finite function
values cancel. -/
private theorem add_nonpos_of_add_le {a b : ℝ} {P Q : Set.Ioi (⊥ : EReal)} {P' Q' : EReal}
    (hP : (P : EReal) < ⊤) (hQ : (Q : EReal) < ⊤) (hPP' : (a : EReal) + P ≤ P')
    (hQQ' : (b : EReal) + Q ≤ Q') (h : P' + Q' ≤ (P : EReal) + Q) : a + b ≤ 0 := by
  have hsum := (add_le_add hPP' hQQ').trans h
  rw [← EReal.coe_toReal hP.ne P.2.ne', ← EReal.coe_toReal hQ.ne Q.2.ne', ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum
  linarith

/-- Helper for Proposition 24.12: `d ^ 2 ≤ d * e` implies `|d| ≤ |e|`. -/
private theorem abs_le_abs_of_sq_le_mul {d e : ℝ} (h : d ^ 2 ≤ d * e) : |d| ≤ |e| := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [abs_zero]
    exact abs_nonneg e
  · refine le_of_mul_le_mul_left ?_ (abs_pos.2 hd)
    calc |d| * |d| = d ^ 2 := by rw [abs_mul_abs_self, sq]
      _ ≤ d * e := h
      _ ≤ |d * e| := le_abs_self _
      _ = |d| * |e| := abs_mul d e

/-- Helper for Proposition 24.12: a proximal point has a finite function value. -/
private theorem prox_mem_effectiveDomain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (x : H) : (f (Prox[f, hf] x) : EReal) < ⊤ := by
  obtain ⟨w, hw⟩ := hf.2.nonempty
  have hle := (isProxPoint_iff_forall_inner_add_le f hf.2 x _).1
    (proximityOperator_isProxPoint f (hasUniqueProxPoint_of_mem_gammaZero f hf) x) w
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, EReal.coe_add_top] at hle
  exact absurd (mem_effectiveDomain_iff.1 hw) (not_lt.2 hle)

/-- Helper for Proposition 24.12: the proximity operator of a function in `Γ₀(ℝ)` is
nonexpansive. -/
private theorem abs_prox_sub_prox_le {f : ℝ → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(ℝ)) (s t : ℝ) :
    |Prox[f, hf] s - Prox[f, hf] t| ≤ |s - t| := by
  have hprox := fun r ↦ (isProxPoint_iff_forall_inner_add_le f hf.2 r _).1
    (proximityOperator_isProxPoint f (hasUniqueProxPoint_of_mem_gammaZero f hf) r)
  have h := add_nonpos_of_add_le (prox_mem_effectiveDomain hf s) (prox_mem_effectiveDomain hf t)
    (hprox s (Prox[f, hf] t)) (hprox t (Prox[f, hf] s)) (add_comm _ _).le
  simp only [RCLike.inner_apply, conj_trivial] at h
  refine abs_le_abs_of_sq_le_mul ?_
  linarith

end Scalars

section ReplaceCoordinate

open scoped Classical in
/-- Helper for Proposition 24.12: the vector `p` with its `i`th coordinate replaced by `t`. -/
private def replaceCoord (p : ell2) (i : I) (t : ℝ) : ell2 :=
  p + lp.single 2 i (t - p i)

private theorem replaceCoord_self (p : ell2) (i : I) (t : ℝ) : replaceCoord p i t i = t := by
  classical
  rw [replaceCoord, lp.coeFn_add, Pi.add_apply, lp.single_apply_self, add_sub_cancel]

private theorem replaceCoord_ne (p : ell2) {i j : I} (hij : j ≠ i) (t : ℝ) :
    replaceCoord p i t j = p j := by
  classical
  rw [replaceCoord, lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hij, add_zero]

private theorem inner_replaceCoord_sub (p v : ell2) (i : I) (t : ℝ) :
    ⟪replaceCoord p i t - p, v⟫_ℝ = (t - p i) * v i := by
  classical
  rw [replaceCoord, add_sub_cancel_left, lp.inner_single_left]
  simp [mul_comm]

/-- Helper for Proposition 24.12: a partial sum at `replaceCoord p i t`, for an index set that
contains `i`. -/
private theorem sum_replaceCoord_of_mem [DecidableEq I] (p : ell2) {i : I} (t : ℝ)
    {J : Finset I} (hi : i ∈ J) :
    ∑ j ∈ J, (φ j (replaceCoord p i t j) : EReal) =
      φ i t + ∑ j ∈ J.erase i, (φ j (p j) : EReal) := by
  rw [← Finset.add_sum_erase J _ hi, replaceCoord_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [replaceCoord_ne p (Finset.ne_of_mem_erase hj)]

/-- Helper for Proposition 24.12: a partial sum at `replaceCoord p i t`, for an index set that
does not contain `i`. -/
private theorem sum_replaceCoord_of_notMem (p : ell2) {i : I} (t : ℝ) {J : Finset I}
    (hi : i ∉ J) :
    ∑ j ∈ J, (φ j (replaceCoord p i t j) : EReal) = ∑ j ∈ J, (φ j (p j) : EReal) :=
  Finset.sum_congr rfl fun j hj ↦ by
    rw [replaceCoord_ne p (fun h : j = i ↦ hi (h ▸ hj))]

/-- Helper for Proposition 24.12: for an infinite index set, every finite partial sum is at most
the Hilbert sum. -/
private theorem sum_le_hilbertSum [Infinite I] (p : ell2) (J : Finset I) :
    ∑ j ∈ J, (φ j (p j) : EReal) ≤ hilbertSum φ p := by
  rw [hilbertSum_apply, hilbertSumFunction_apply_of_infinite]
  exact le_sSup ⟨J, rfl⟩

/-- Helper for Proposition 24.12: exchanging the `i`th coordinates of `p` and `q` does not increase
the sum of the two values of the Hilbert-sum penalty. No sign condition is needed. -/
private theorem hilbertSum_replaceCoord_add_le (p q : ell2) (i : I) :
    (hilbertSum φ (replaceCoord p i (q i)) : EReal) + hilbertSum φ (replaceCoord q i (p i)) ≤
      (hilbertSum φ p : EReal) + hilbertSum φ q := by
  classical
  by_cases hI : Finite I
  · letI : Fintype I := Fintype.ofFinite I
    simp only [hilbertSum_apply, hilbertSumFunction_apply_of_finite]
    rw [sum_replaceCoord_of_mem φ p _ (Finset.mem_univ i),
      sum_replaceCoord_of_mem φ q _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (φ j (p j) : EReal)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (φ j (q j) : EReal)) (Finset.mem_univ i)]
    exact le_of_eq (by ac_rfl)
  · haveI : Infinite I := not_finite_iff_infinite.1 hI
    -- It is enough to compare all pairs of finite partial sums.
    refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
    rw [hilbertSum_apply, hilbertSumFunction_apply_of_infinite] at ha hb
    obtain ⟨_, ⟨J, rfl⟩, hJ⟩ := lt_sSup_iff.1 ha
    obtain ⟨_, ⟨K, rfl⟩, hK⟩ := lt_sSup_iff.1 hb
    refine (add_le_add hJ.le hK.le).trans ?_
    change ∑ j ∈ J, (φ j (replaceCoord p i (q i) j) : EReal) +
      ∑ j ∈ K, (φ j (replaceCoord q i (p i) j) : EReal) ≤ _
    -- Move the two exchanged terms back to the vectors they come from.
    by_cases hiJ : i ∈ J <;> by_cases hiK : i ∈ K
    · rw [sum_replaceCoord_of_mem φ p _ hiJ, sum_replaceCoord_of_mem φ q _ hiK]
      refine le_trans (le_of_eq ?_) (add_le_add (sum_le_hilbertSum φ p J) (sum_le_hilbertSum φ q K))
      rw [← Finset.add_sum_erase J _ hiJ, ← Finset.add_sum_erase K _ hiK]
      ac_rfl
    · rw [sum_replaceCoord_of_mem φ p _ hiJ, sum_replaceCoord_of_notMem φ q _ hiK]
      refine le_trans (le_of_eq ?_) (add_le_add (sum_le_hilbertSum φ p (J.erase i))
        (sum_le_hilbertSum φ q (insert i K)))
      rw [Finset.sum_insert hiK]
      ac_rfl
    · rw [sum_replaceCoord_of_notMem φ p _ hiJ, sum_replaceCoord_of_mem φ q _ hiK]
      refine le_trans (le_of_eq ?_) (add_le_add (sum_le_hilbertSum φ p (insert i J))
        (sum_le_hilbertSum φ q (K.erase i)))
      rw [Finset.sum_insert hiJ]
      ac_rfl
    · rw [sum_replaceCoord_of_notMem φ p _ hiJ, sum_replaceCoord_of_notMem φ q _ hiK]
      exact add_le_add (sum_le_hilbertSum φ p J) (sum_le_hilbertSum φ q K)

/-- Helper for Proposition 24.12: replacing one coordinate of `p` changes the Hilbert-sum penalty
by at most the change of the corresponding term, provided `I` is finite or all functions are
nonnegative. -/
private theorem hilbertSum_replaceCoord_add_term_le
    (hI : Finite I ∨ ∀ i t, 0 ≤ (φ i t : EReal)) (p : ell2) (i : I) (t : ℝ) :
    (hilbertSum φ (replaceCoord p i t) : EReal) + φ i (p i) ≤
      (hilbertSum φ p : EReal) + φ i t := by
  classical
  by_cases hfin : Finite I
  · letI : Fintype I := Fintype.ofFinite I
    simp only [hilbertSum_apply, hilbertSumFunction_apply_of_finite]
    rw [sum_replaceCoord_of_mem φ p _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ (φ j (p j) : EReal)) (Finset.mem_univ i)]
    exact le_of_eq (by ac_rfl)
  · haveI : Infinite I := not_finite_iff_infinite.1 hfin
    have hnonneg := hI.resolve_left hfin
    refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
    rw [hilbertSum_apply, hilbertSumFunction_apply_of_infinite] at ha
    obtain ⟨_, ⟨J, rfl⟩, hJ⟩ := lt_sSup_iff.1 ha
    refine (add_le_add hJ.le hb.le).trans ?_
    change ∑ j ∈ J, (φ j (replaceCoord p i t j) : EReal) + _ ≤ _
    -- Enlarging the partial sum by the index `i` only increases it.
    have hsub : ∑ j ∈ J, (φ j (replaceCoord p i t j) : EReal) ≤
        ∑ j ∈ insert i J, (φ j (replaceCoord p i t j) : EReal) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert i J) fun j _ _ ↦ hnonneg j _
    refine (add_le_add hsub le_rfl).trans ?_
    rw [sum_replaceCoord_of_mem φ p _ (Finset.mem_insert_self i J)]
    refine le_trans (le_of_eq ?_) (add_le_add (sum_le_hilbertSum φ p (insert i J)) le_rfl)
    rw [← Finset.add_sum_erase _ (fun j ↦ (φ j (p j) : EReal)) (Finset.mem_insert_self i J)]
    ac_rfl

end ReplaceCoordinate

section CoordinatewiseProx

variable (hφ : ∀ i, φ i ∈ Γ₀(ℝ))

/-- Helper for Proposition 24.12: if the coordinatewise proximal values at `0` are square summable,
then so are the values at every point of `ℓ²(I)`, because each `Prox_{φᵢ}` is nonexpansive. The
hypothesis holds when `I` is finite, and when `0` minimizes every `φᵢ`; it can fail otherwise, for
example when every `φᵢ` is the indicator of `{1}` and `I` is infinite. -/
theorem hilbertSumCoordinatewiseProx_memℓp
    (h0 : Memℓp (fun i ↦ Prox[φ i, hφ i] 0) 2) (x : ell2) :
    Memℓp (fun i ↦ Prox[φ i, hφ i] (x i)) 2 := by
  refine ((lp.memℓp x).norm.add h0.norm).mono fun i ↦ ?_
  have hle := abs_prox_sub_prox_le (hφ i) (x i) 0
  rw [sub_zero] at hle
  calc ‖Prox[φ i, hφ i] (x i)‖
      = ‖(Prox[φ i, hφ i] (x i) - Prox[φ i, hφ i] 0) + Prox[φ i, hφ i] 0‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖Prox[φ i, hφ i] (x i) - Prox[φ i, hφ i] 0‖ + ‖Prox[φ i, hφ i] 0‖ := norm_add_le _ _
    _ ≤ ‖x i‖ + ‖Prox[φ i, hφ i] 0‖ := add_le_add hle le_rfl

open scoped Classical in
/-- The coordinatewise proximal vector for the Hilbert-sum penalty
`x ↦ ⨁ i, φᵢ(xᵢ)`, namely `x ↦ (Prox_{φᵢ}(xᵢ))ᵢ`. By convention the value is `0` when these
coordinates are not square summable; see `hilbertSumCoordinatewiseProx_memℓp`. -/
def hilbertSumCoordinatewiseProx
    : ell2 → ell2 :=
  fun x ↦
    if h : Memℓp (fun i ↦ Prox[φ i, hφ i] (x i)) 2 then
      ⟨fun i ↦ Prox[φ i, hφ i] (x i), h⟩
    else 0

/-- If the coordinatewise proximal values at `0` are square summable, then the `i`th coordinate of
`hilbertSumCoordinatewiseProx φ hφ x` is `Prox_{φᵢ}(xᵢ)`. -/
@[simp] theorem hilbertSumCoordinatewiseProx_apply
    (h0 : Memℓp (fun i ↦ Prox[φ i, hφ i] 0) 2) (x : ell2) (i : I) :
    hilbertSumCoordinatewiseProx φ hφ x i = Prox[φ i, hφ i] (x i) := by
  rw [hilbertSumCoordinatewiseProx, dif_pos (hilbertSumCoordinatewiseProx_memℓp φ hφ h0 x)]

/-- Helper for Proposition 24.12: a vector of `ℓ²(I)` whose coordinates are the values
`Prox_{φᵢ}(xᵢ)` is `hilbertSumCoordinatewiseProx φ hφ x`. -/
private theorem hilbertSumCoordinatewiseProx_eq_of_forall {x p : ell2}
    (h : ∀ i, p i = Prox[φ i, hφ i] (x i)) : hilbertSumCoordinatewiseProx φ hφ x = p := by
  have hmem : Memℓp (fun i ↦ Prox[φ i, hφ i] (x i)) 2 := by
    rw [← funext h]
    exact lp.memℓp p
  rw [hilbertSumCoordinatewiseProx, dif_pos hmem]
  exact lp.ext (funext fun i ↦ (h i).symm)

end CoordinatewiseProx

section HilbertSum

/-- Helper for Proposition 24.12: each term `x ↦ φᵢ(xᵢ)` belongs to `Γ(ℓ²(I))`. -/
private theorem coordinate_term_mem_gamma (hφ : ∀ i, φ i ∈ Γ₀(ℝ)) (i : I) :
    (fun x : ell2 ↦ (φ i (x i) : EReal)) ∈ gamma ell2 := by
  classical
  have hcomp := mem_gamma_comp_continuousLinearMap (φ i).asEReal
    (innerSL ℝ (lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ)))
    (asEReal_mem_gamma_of_mem_gammaZero (hφ i))
  have hfun : (φ i).asEReal ∘ innerSL ℝ (lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ)) =
      fun x : ell2 ↦ (φ i (x i) : EReal) := by
    funext x
    rw [Function.comp_apply, innerSL_apply_apply, lp.inner_single_left]
    simp
  rwa [hfun] at hcomp

/-- Proposition 24.12 (1): if each `φᵢ ∈ Γ₀(ℝ)` satisfies `φᵢ ≥ φᵢ(0) = 0`,
then the Hilbert-sum penalty `x ↦ ⨁ i, φᵢ(xᵢ)` belongs to `Γ₀(ℓ²(I))`. -/
theorem hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hmin : ∀ i x, (φ i 0 : EReal) ≤ (φ i x : EReal))
    (hzero : ∀ i, (φ i 0 : EReal) = 0)
    : hilbertSum φ ∈ Γ₀(ell2) := by
  -- Finite partial sums lie in `Γ(ℓ²(I))` by Corollary 9.4, and suprema by Proposition 9.3.
  have hpartial : ∀ J : Finset I,
      (fun x : ell2 ↦ ∑ i ∈ J, (φ i (x i) : EReal)) ∈ gamma ell2 := fun J ↦
    finset_sum_mem_gamma (fun i (x : ell2) ↦ (φ i (x i) : EReal)) J
      (coordinate_term_mem_gamma φ hφ) (fun i x ↦ (φ i (x i)).property.ne')
  have hvalue : ∀ J : Finset I, ∑ i ∈ J, (φ i ((0 : ell2) i) : EReal) = 0 := fun J ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [lp.coeFn_zero, Pi.zero_apply, hzero i]
  have hmain : (hilbertSum φ).asEReal ∈ gamma ell2 ∧ (hilbertSum φ 0 : EReal) = 0 := by
    by_cases hI : Finite I
    · letI : Fintype I := Fintype.ofFinite I
      have hfun : (hilbertSum φ).asEReal = fun x : ell2 ↦ ∑ i, (φ i (x i) : EReal) := by
        funext x
        rw [hilbertSum_asEReal, hilbertSumFunction_apply_of_finite]
      exact ⟨hfun ▸ hpartial Finset.univ, (congrFun hfun 0).trans (hvalue _)⟩
    · haveI : Infinite I := not_finite_iff_infinite.1 hI
      have hfun : (hilbertSum φ).asEReal =
          fun x : ell2 ↦ ⨆ J : Finset I, ∑ i ∈ J, (φ i (x i) : EReal) := by
        funext x
        rw [hilbertSum_asEReal, hilbertSumFunction_apply_of_infinite]
        rfl
      refine ⟨hfun ▸ iSup_mem_gamma _ hpartial, (congrFun hfun 0).trans ?_⟩
      simp only [hvalue, ciSup_const]
  have hproper : IsProper (hilbertSum φ).asEReal :=
    ⟨fun x ↦ (hilbertSum φ x).2.ne', 0, by
      rw [mem_dom_iff, Function.asEReal_apply, hmain.2]
      exact EReal.zero_lt_top⟩
  exact properIoi_mem_gammaZero_of_mem_gamma hproper hmain.1

section GammaZero

/-- Helper for Proposition 24.12: the variational inequality for the proximal point of the
Hilbert-sum penalty, tested with one coordinate replaced. -/
private theorem prox_hilbertSum_replaceCoord_le
    (hHilbertSum : hilbertSum φ ∈ Γ₀(ell2)) (x : ell2) (i : I) (t : ℝ) :
    (((t - Prox[hilbertSum φ, hHilbertSum] x i) *
        (x i - Prox[hilbertSum φ, hHilbertSum] x i) : ℝ) : EReal) +
        hilbertSum φ (Prox[hilbertSum φ, hHilbertSum] x) ≤
      hilbertSum φ (replaceCoord (Prox[hilbertSum φ, hHilbertSum] x) i t) := by
  have hle := (isProxPoint_iff_forall_inner_add_le (hilbertSum φ) hHilbertSum.2 x _).1
    (proximityOperator_isProxPoint (hilbertSum φ)
      (hasUniqueProxPoint_of_mem_gammaZero (hilbertSum φ) hHilbertSum) x)
    (replaceCoord (Prox[hilbertSum φ, hHilbertSum] x) i t)
  rwa [inner_replaceCoord_sub, lp.coeFn_sub, Pi.sub_apply] at hle

/-- If the packaged Hilbert-sum penalty is already known to lie in `Γ₀(ℓ²(I))`, and if `I` is finite
or every `φᵢ` is nonnegative, then its proximity operator agrees with the coordinatewise proximal
map. For infinite `I` the penalty is a supremum of finite partial sums, which ignores negative
values, so the sign condition cannot be dropped there. -/
theorem prox_hilbertSum_eq_coordinatewise_of_mem_gammaZero
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hI : Finite I ∨ ∀ i t, 0 ≤ (φ i t : EReal))
    (hHilbertSum : hilbertSum φ ∈ Γ₀(ell2))
    (x : ell2) :
    Prox[hilbertSum φ, hHilbertSum] x =
      hilbertSumCoordinatewiseProx φ hφ x := by
  refine (hilbertSumCoordinatewiseProx_eq_of_forall φ hφ fun i ↦ ?_).symm
  set p : ell2 := Prox[hilbertSum φ, hHilbertSum] x with hp
  -- The `i`th coordinate of `p` satisfies the variational inequality for `Prox_{φᵢ}(xᵢ)`.
  refine eq_proximityOperator_of_isProxPoint (φ i) (hasUniqueProxPoint_of_mem_gammaZero _ (hφ i))
    ((isProxPoint_iff_forall_inner_add_le (φ i) (hφ i).2 (x i) (p i)).2 fun t ↦ ?_)
  have hfinite : (hilbertSum φ p : EReal) < ⊤ := prox_mem_effectiveDomain hHilbertSum x
  have hle : (((t - p i) * (x i - p i) : ℝ) : EReal) + hilbertSum φ p + φ i (p i) ≤
      (hilbertSum φ p : EReal) + φ i t :=
    (add_le_add (prox_hilbertSum_replaceCoord_le φ hHilbertSum x i t) le_rfl).trans
      (hilbertSum_replaceCoord_add_term_le φ hI p i t)
  -- Cancel the finite value of the penalty at `p`.
  have hcancel : (hilbertSum φ p : EReal) +
      ((((t - p i) * (x i - p i) : ℝ) : EReal) + φ i (p i)) ≤
      (hilbertSum φ p : EReal) + φ i t := by
    refine le_trans (le_of_eq ?_) hle
    ac_rfl
  rw [← EReal.coe_toReal hfinite.ne (hilbertSum φ p).2.ne'] at hcancel
  have hinner : ⟪t - p i, x i - p i⟫_ℝ = (t - p i) * (x i - p i) := by
    simp [mul_comm]
  rw [hinner]
  exact (EReal.addLECancellable_coe _).add_le_add_iff_left.1 hcancel

/-- Helper for Proposition 24.12: the proximity operator of the Hilbert-sum penalty is nonexpansive
in each coordinate separately. -/
private theorem abs_prox_hilbertSum_sub_le
    (hHilbertSum : hilbertSum φ ∈ Γ₀(ell2)) (x y : ell2) (i : I) :
    |Prox[hilbertSum φ, hHilbertSum] x i - Prox[hilbertSum φ, hHilbertSum] y i| ≤
      |x i - y i| := by
  set p : ell2 := Prox[hilbertSum φ, hHilbertSum] x with hp
  set q : ell2 := Prox[hilbertSum φ, hHilbertSum] y with hq
  -- Exchange the `i`th coordinates of the two proximal points and add the two inequalities.
  have h := add_nonpos_of_add_le (prox_mem_effectiveDomain hHilbertSum x)
    (prox_mem_effectiveDomain hHilbertSum y)
    (prox_hilbertSum_replaceCoord_le φ hHilbertSum x i (q i))
    (prox_hilbertSum_replaceCoord_le φ hHilbertSum y i (p i))
    (hilbertSum_replaceCoord_add_le φ p q i)
  rw [← hp, ← hq] at h
  refine abs_le_abs_of_sq_le_mul ?_
  nlinarith

/-- Helper for Proposition 24.12: in `ℓ²(I)`, a sequence that stays at bounded distance from `z₀`
and converges to `z₀` in every coordinate converges weakly to `z₀`. -/
private theorem tendsto_toWeakSpace_of_tendsto_coord {z : ℕ → ell2} {z₀ : ell2} {M : ℝ}
    (hM : ∀ n, ‖z n - z₀‖ ≤ M) (hcoord : ∀ i, Tendsto (fun n ↦ z n i) atTop (𝓝 (z₀ i))) :
    Tendsto (fun n ↦ toWeakSpace ℝ ell2 (z n)) atTop (𝓝 (toWeakSpace ℝ ell2 z₀)) := by
  classical
  have hinjective : Function.Injective (topDualPairing ℝ ell2).flip := fun a b hab ↦
    ext_inner_left ℝ fun w ↦ DFunLike.congr_fun hab (innerSL ℝ w)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinjective).2 fun f ↦ ?_
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ ell2).surjective f
  -- It suffices that `⟪w, z n - z₀⟫` tends to `0`; approximate `w` by finitely many coordinates.
  have hdiff : Tendsto (fun n ↦ ⟪w, z n - z₀⟫_ℝ) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hδ : 0 < ε / (2 * (M + 1)) := by positivity
    have happrox : Tendsto (fun J : Finset I ↦ ‖∑ i ∈ J, lp.single 2 i (w i) - w‖) atTop
        (𝓝 0) := by
      simpa using ((lp.hasSum_single ENNReal.ofNat_ne_top w).sub_const w).norm
    obtain ⟨J, hJ⟩ := (happrox.eventually_lt_const hδ).exists
    have hterm : ∀ i ∈ J,
        Tendsto (fun n ↦ ⟪lp.single 2 i (w i), z n - z₀⟫_ℝ) atTop (𝓝 0) := by
      intro i _
      have hzero : Tendsto (fun n ↦ (z n i - z₀ i) * w i) atTop (𝓝 ((z₀ i - z₀ i) * w i)) :=
        ((hcoord i).sub_const _).mul_const _
      rw [sub_self, zero_mul] at hzero
      refine hzero.congr fun n ↦ ?_
      rw [lp.inner_single_left, lp.coeFn_sub, Pi.sub_apply]
      simp
    have hfinite := tendsto_finsetSum J hterm
    rw [Finset.sum_const_zero] at hfinite
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hfinite (ε / 2) (half_pos hε)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hsmall := hn₀ n hn
    rw [dist_zero_right, ← sum_inner] at hsmall
    rw [dist_zero_right]
    have hsplit : ⟪w, z n - z₀⟫_ℝ = ⟪∑ i ∈ J, lp.single 2 i (w i), z n - z₀⟫_ℝ -
        ⟪∑ i ∈ J, lp.single 2 i (w i) - w, z n - z₀⟫_ℝ := by
      rw [inner_sub_left, sub_sub_cancel]
    calc ‖⟪w, z n - z₀⟫_ℝ‖
        ≤ ‖⟪∑ i ∈ J, lp.single 2 i (w i), z n - z₀⟫_ℝ‖ +
          ‖⟪∑ i ∈ J, lp.single 2 i (w i) - w, z n - z₀⟫_ℝ‖ := by
          rw [hsplit]
          exact norm_sub_le _ _
      _ ≤ ‖⟪∑ i ∈ J, lp.single 2 i (w i), z n - z₀⟫_ℝ‖ + ε / (2 * (M + 1)) * M := by
          gcongr
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul hJ.le (hM n) (norm_nonneg _) (by positivity))
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
      _ = ε := add_halves ε
  have hlim := hdiff.add_const ⟪w, z₀⟫_ℝ
  rw [zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [inner_sub_right, sub_add_cancel]
  rfl

/-- If the packaged Hilbert-sum penalty is already known to lie in `Γ₀(ℓ²(I))`, then its
proximity operator is weakly sequentially continuous. -/
theorem prox_hilbertSum_tendsto_toWeakSpace_of_mem_gammaZero
    (hHilbertSum : hilbertSum φ ∈ Γ₀(ell2))
    {xSeq : ℕ → ell2} {x : ell2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ ell2 (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ ell2 x))) :
    Tendsto
      (fun n ↦
        toWeakSpace ℝ ell2 (Prox[hilbertSum φ, hHilbertSum] (xSeq n)))
      atTop
      (𝓝 <| toWeakSpace ℝ ell2 (Prox[hilbertSum φ, hHilbertSum] x)) := by
  classical
  -- A weakly convergent sequence is bounded and converges in every coordinate, and the proximity
  -- operator is nonexpansive in each coordinate.
  obtain ⟨M, hM⟩ := (bounded_range_of_tendsto_weakly hx).subset_closedBall x
  refine tendsto_toWeakSpace_of_tendsto_coord (M := M) (fun n ↦ ?_) fun i ↦ ?_
  · have hle : ‖Prox[hilbertSum φ, hHilbertSum] (xSeq n) - Prox[hilbertSum φ, hHilbertSum] x‖ ≤
        ‖xSeq n - x‖ := lp.norm_mono two_ne_zero fun i ↦ by
      simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
        abs_prox_hilbertSum_sub_le φ hHilbertSum (xSeq n) x i
    exact hle.trans (mem_closedBall_iff_norm.1 (hM (Set.mem_range_self n)))
  · have hcoord : Tendsto (fun n ↦ xSeq n i) atTop (𝓝 (x i)) := by
      have heval := ((WeakBilin.eval_continuous (topDualPairing ℝ ell2).flip
        (innerSL ℝ (lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ)))).tendsto _).comp hx
      have hinner : ∀ y : ell2,
          ⟪lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ), y⟫_ℝ = y i := fun y ↦ by
        rw [lp.inner_single_left]
        simp
      change Tendsto (fun n ↦ ⟪lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ), xSeq n⟫_ℝ) atTop
        (𝓝 ⟪lp.single (E := fun _ : I ↦ ℝ) 2 i (1 : ℝ), x⟫_ℝ) at heval
      simpa only [hinner] using heval
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ ?_) (tendsto_iff_dist_tendsto_zero.1 hcoord))
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_prox_hilbertSum_sub_le φ hHilbertSum (xSeq n) x i

/-- If the packaged Hilbert-sum penalty already lies in `Γ₀(ℓ²(I))`, and if `I` is finite or every
`φᵢ` is nonnegative, then the source-facing coordinatewise proximal map is weakly sequentially
continuous. -/
theorem hilbertSumCoordinatewiseProx_tendsto_toWeakSpace_of_mem_gammaZero
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hI : Finite I ∨ ∀ i t, 0 ≤ (φ i t : EReal))
    (hHilbertSum : hilbertSum φ ∈ Γ₀(ell2))
    {xSeq : ℕ → ell2} {x : ell2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ ell2 (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ ell2 x))) :
    Tendsto
      (fun n ↦ toWeakSpace ℝ ell2 (hilbertSumCoordinatewiseProx φ hφ (xSeq n)))
      atTop
      (𝓝 <| toWeakSpace ℝ ell2 (hilbertSumCoordinatewiseProx φ hφ x)) := by
  have hEq :
      ∀ x : ell2,
        Prox[hilbertSum φ, hHilbertSum] x = hilbertSumCoordinatewiseProx φ hφ x :=
    prox_hilbertSum_eq_coordinatewise_of_mem_gammaZero φ hφ hI hHilbertSum
  simpa [hEq] using prox_hilbertSum_tendsto_toWeakSpace_of_mem_gammaZero φ hHilbertSum hx

end GammaZero

/-- Proposition 24.12 (2): for the Hilbert-sum penalty `f = ⨁ i, φᵢ`
on `ℓ²(I)`, the proximity operator acts coordinatewise:
`Prox_f((ξᵢ)ᵢ) = (Prox_{φᵢ}(ξᵢ))ᵢ`. -/
theorem prox_hilbertSum_eq_coordinatewise
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hmin : ∀ i x, (φ i 0 : EReal) ≤ (φ i x : EReal))
    (hzero : ∀ i, (φ i 0 : EReal) = 0)
    (x : ell2) :
    Prox[hilbertSum φ,
      hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero] x =
      hilbertSumCoordinatewiseProx φ hφ x := by
  have hHilbertSum : hilbertSum φ ∈ Γ₀(ell2) :=
    hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero
  simpa [hHilbertSum] using
    prox_hilbertSum_eq_coordinatewise_of_mem_gammaZero φ hφ
      (Or.inr fun i t ↦ (hzero i).symm.le.trans (hmin i t)) hHilbertSum x

/-- Proposition 24.12 (3): for the Hilbert-sum penalty `f = ⨁ i, φᵢ`
on `ℓ²(I)`, the proximity operator is weakly sequentially continuous. -/
theorem prox_hilbertSum_tendsto_toWeakSpace
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hmin : ∀ i x, (φ i 0 : EReal) ≤ (φ i x : EReal))
    (hzero : ∀ i, (φ i 0 : EReal) = 0)
    {xSeq : ℕ → ell2} {x : ell2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ ell2 (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ ell2 x))) :
    Tendsto
      (fun n ↦
        toWeakSpace ℝ ell2
          (Prox[hilbertSum φ,
            hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero]
            (xSeq n)))
      atTop
      (𝓝 <| toWeakSpace ℝ ell2
        (Prox[hilbertSum φ,
          hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero] x)) := by
  have hHilbertSum : hilbertSum φ ∈ Γ₀(ell2) :=
    hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero
  simpa [hHilbertSum] using
    prox_hilbertSum_tendsto_toWeakSpace_of_mem_gammaZero φ hHilbertSum hx

/-- Proposition 24.12 (3), rewritten on the source-facing coordinatewise proximal map:
`x ↦ (Prox_{φᵢ}(xᵢ))ᵢ` is weakly sequentially continuous on `ℓ²(I)`. -/
theorem hilbertSumCoordinatewiseProx_tendsto_toWeakSpace
    (hφ : ∀ i, φ i ∈ Γ₀(ℝ))
    (hmin : ∀ i x, (φ i 0 : EReal) ≤ (φ i x : EReal))
    (hzero : ∀ i, (φ i 0 : EReal) = 0)
    {xSeq : ℕ → ell2} {x : ell2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ ell2 (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ ell2 x))) :
    Tendsto
      (fun n ↦ toWeakSpace ℝ ell2 (hilbertSumCoordinatewiseProx φ hφ (xSeq n)))
      atTop
      (𝓝 <| toWeakSpace ℝ ell2 (hilbertSumCoordinatewiseProx φ hφ x)) := by
  have hHilbertSum : hilbertSum φ ∈ Γ₀(ell2) :=
    hilbertSum_mem_gammaZero_of_forall_mem_gammaZero_of_min_zero φ hφ hmin hzero
  exact hilbertSumCoordinatewiseProx_tendsto_toWeakSpace_of_mem_gammaZero φ hφ
    (Or.inr fun i t ↦ (hzero i).symm.le.trans (hmin i t)) hHilbertSum hx

end HilbertSum

end ERealFunction
