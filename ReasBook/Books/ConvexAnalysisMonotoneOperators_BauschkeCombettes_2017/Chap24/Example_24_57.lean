/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Corollary_14_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_56

open scoped InnerProductSpace Pointwise

universe u

namespace ERealFunction

noncomputable section

section QuadraticPerspectiveFormula

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem halfSquaredNorm_recession_zero :
    (recessionFunction (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
      halfSquaredNorm_mem_gammaZero.2.nonempty (0 : H) : EReal) = 0 := by
  rw [recessionFunction_apply]
  have himage :
      ((fun y : H ↦
          (halfSquaredNorm (y + 0) : EReal) - (halfSquaredNorm y : EReal)) ''
        effectiveDomain (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))) =
        ({0} : Set EReal) := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_top : (halfSquaredNorm y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
      have hy_bot : (halfSquaredNorm y : EReal) ≠ ⊥ := by
        exact ne_of_gt (show (⊥ : EReal) < (halfSquaredNorm y : EReal) from (halfSquaredNorm y).2)
      simpa using EReal.sub_self hy_top hy_bot
    · intro ha
      have hdom :
          (effectiveDomain (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))).Nonempty :=
        halfSquaredNorm_mem_gammaZero.2.nonempty
      rcases hdom with ⟨y, hy⟩
      rw [Set.mem_singleton_iff] at ha
      subst a
      have hy_top : (halfSquaredNorm y : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hy)
      have hy_bot : (halfSquaredNorm y : EReal) ≠ ⊥ := by
        exact ne_of_gt (show (⊥ : EReal) < (halfSquaredNorm y : EReal) from (halfSquaredNorm y).2)
      exact ⟨y, hy, by simpa using EReal.sub_self hy_top hy_bot⟩
  change sSup
      (((fun y : H ↦
          (halfSquaredNorm (y + 0) : EReal) - (halfSquaredNorm y : EReal)) ''
        effectiveDomain (halfSquaredNorm : H → Set.Ioi (⊥ : EReal)))) = 0
  rw [himage]
  simp

private theorem halfSquaredNorm_recession_eq_top_of_ne_zero
    {x : H} (hx : x ≠ 0) :
    (recessionFunction (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
      halfSquaredNorm_mem_gammaZero.2.nonempty x : EReal) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hnorm_sq_pos : 0 < ‖x‖ ^ (2 : ℕ) := by
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  let t : ℝ := |r| / (‖x‖ ^ (2 : ℕ)) + 1
  have ht_pos : 0 < t := by
    dsimp [t]
    positivity
  have hy :
      t • x ∈ effectiveDomain (halfSquaredNorm : H → Set.Ioi (⊥ : EReal)) := by
    rw [mem_effectiveDomain_iff, halfSquaredNorm_apply]
    exact EReal.coe_lt_top _
  have hle :
      ((halfSquaredNorm (t • x + x) : EReal) - (halfSquaredNorm (t • x) : EReal)) ≤
        (recessionFunction (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
          halfSquaredNorm_mem_gammaZero.2.nonempty x : EReal) := by
    rw [recessionFunction_apply]
    exact (isLUB_sSup _).1 ⟨t • x, hy, rfl⟩
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have ht_one_nonneg : 0 ≤ t + 1 := by positivity
  have htx : t • x + x = (t + 1) • x := by
    simpa using (add_smul t 1 x).symm
  have hreal :
      (‖(t + 1) • x‖ ^ (2 : ℕ) / 2 : ℝ) - ‖t • x‖ ^ (2 : ℕ) / 2 =
        (t + 1 / 2) * ‖x‖ ^ (2 : ℕ) := by
    rw [norm_smul, Real.norm_of_nonneg ht_one_nonneg, norm_smul, Real.norm_of_nonneg ht_nonneg]
    ring
  have hincrement :
      ((halfSquaredNorm (t • x + x) : EReal) - (halfSquaredNorm (t • x) : EReal)) =
        (((t + 1 / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    rw [htx, halfSquaredNorm_apply, halfSquaredNorm_apply, ← EReal.coe_sub]
    exact congrArg (fun s : ℝ ↦ (s : EReal)) hreal
  have hgt : r < (t + 1 / 2) * ‖x‖ ^ (2 : ℕ) := by
    have hrewrite : (t + 1 / 2) * ‖x‖ ^ (2 : ℕ) = |r| + (3 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
      dsimp [t]
      field_simp [hnorm_sq_pos.ne']
      ring
    rw [hrewrite]
    have hr_abs : r ≤ |r| := le_abs_self r
    nlinarith [hnorm_sq_pos]
  have hgt' : (r : EReal) < (((t + 1 / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    exact_mod_cast hgt
  have hle' :
      ((((t + 1 / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal)) ≤
        (recessionFunction (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
          halfSquaredNorm_mem_gammaZero.2.nonempty x : EReal) := by
    have hle'' := hle
    rwa [hincrement] at hle''
  exact lt_of_lt_of_le hgt' hle'

/-- On the positive-height branch, the closed perspective of `halfSquaredNorm` is the quadratic
quotient from `(24.112)`. -/
theorem closedPerspective_halfSquaredNorm_apply_of_pos
    (ξ : ℝ) (x : H) (hξ : 0 < ξ) :
    (closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty (ξ, x) : EReal) =
      (((‖x‖ ^ (2 : ℕ) / (2 * ξ) : ℝ) : EReal)) := by
  rw [closedPerspective_coe]
  rw [closedPerspectiveEReal_apply_of_ne_zero
    halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty hξ.ne']
  rw [perspective_apply_of_pos _ hξ, halfSquaredNorm_apply]
  have hnorm_smul : ‖ξ⁻¹ • x‖ = ξ⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ.le)]
  have hreal :
      ξ * (‖ξ⁻¹ • x‖ ^ (2 : ℕ) / 2) = ‖x‖ ^ (2 : ℕ) / (2 * ξ) := by
    rw [hnorm_smul]
    field_simp [hξ.ne']
  exact_mod_cast hreal

/-- At the origin, the closed perspective of `halfSquaredNorm` is `0`. -/
theorem closedPerspective_halfSquaredNorm_apply_zero_zero :
    (closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty (0, (0 : H)) :
      EReal) = 0 := by
  rw [closedPerspective_coe, closedPerspectiveEReal_apply_zero, halfSquaredNorm_recession_zero]

/-- On the zero-height slice away from the origin, the closed perspective of `halfSquaredNorm`
is `+∞`. -/
theorem closedPerspective_halfSquaredNorm_apply_zero_of_ne_zero
    (x : H) (hx : x ≠ 0) :
    (closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty (0, x) : EReal) =
      ⊤ := by
  rw [closedPerspective_coe, closedPerspectiveEReal_apply_zero]
  exact halfSquaredNorm_recession_eq_top_of_ne_zero hx

/-- On negative heights, the closed perspective of `halfSquaredNorm` is `+∞`. -/
theorem closedPerspective_halfSquaredNorm_apply_of_neg
    (ξ : ℝ) (x : H) (hξ : ξ < 0) :
    (closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty (ξ, x) : EReal) =
      ⊤ := by
  rw [closedPerspective_coe]
  rw [closedPerspectiveEReal_apply_of_ne_zero
    halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty (ne_of_lt hξ)]
  simp [perspective, le_of_lt hξ]

end QuadraticPerspectiveFormula

section QuadraticPerspectiveExample

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax
attribute [local instance] scalar_prod_pseudoMetricSpace_l2
attribute [local instance] scalar_prod_normedAddCommGroup_l2
attribute [local instance] scalar_prod_normedSpace_l2
attribute [local instance] scalar_prod_completeSpace_l2
attribute [local instance] scalar_prod_innerProductSpace_l2

omit [CompleteSpace H] in
/-- Helper for Example 24.57: `‖·‖² / 2` is its own packaged conjugate. -/
private theorem halfSquaredNorm_gammaZeroConjugate :
    (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))∗[halfSquaredNorm_mem_gammaZero] =
      halfSquaredNorm :=
  funext fun u ↦ Subtype.ext (congrFun fenchelConjugate_halfSquaredNorm u)

omit [CompleteSpace H] in
/-- Helper for Example 24.57: the conjugate of `‖·‖² / 2` is finite everywhere. -/
private theorem effectiveDomain_halfSquaredNorm_gammaZeroConjugate :
    effectiveDomain ((halfSquaredNorm : H → Set.Ioi (⊥ : EReal))∗[halfSquaredNorm_mem_gammaZero]) =
      Set.univ := by
  rw [halfSquaredNorm_gammaZeroConjugate]
  refine Set.eq_univ_of_forall fun u ↦ mem_effectiveDomain_iff.2 ?_
  rw [halfSquaredNorm_apply]
  exact EReal.coe_lt_top _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Example 24.57: the coefficient `ξ + γ φ*(y)` for `φ = ‖·‖² / 2`. -/
private theorem quadraticCoefficient_eq_coe (γ : PosReal) (ξ : ℝ) (y : H) :
    (ξ : EReal) + ((γ : ℝ) : EReal) * (halfSquaredNorm y : EReal) =
      ((ξ + (γ : ℝ) * (‖y‖ ^ 2 / 2) : ℝ) : EReal) := by
  rw [halfSquaredNorm_apply, ← EReal.coe_mul, ← EReal.coe_add]

omit [CompleteSpace H] in
/-- Helper for Example 24.57: the subdifferential of `‖·‖² / 2` at `p` is `{p}`. -/
private theorem mem_subdifferential_halfSquaredNorm_iff {p u : H} :
    u ∈ (∂ (halfSquaredNorm : H → Set.Ioi (⊥ : EReal))) p ↔ u = p := by
  have hle : ∀ y : H, ((⟪y - p, u⟫_ℝ : ℝ) : EReal) + (halfSquaredNorm p : EReal) ≤
      (halfSquaredNorm y : EReal) ↔ ⟪y - p, u⟫_ℝ + ‖p‖ ^ 2 / 2 ≤ ‖y‖ ^ 2 / 2 := fun y ↦ by
    rw [halfSquaredNorm_apply, halfSquaredNorm_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mem_subdifferential_iff]
  constructor
  · intro h
    -- Test the subgradient inequality at `u` itself.
    have hu := (hle u).1 (h u)
    have hsq := norm_sub_sq_real u p
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hu
    have h0 : ‖u - p‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
  · rintro rfl y
    refine (hle y).2 ?_
    have hsq := norm_sub_sq_real y u
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖y - u‖]

/-- Helper for Example 24.57: Proposition 24.56 (4) for `φ = ‖·‖² / 2`, in real coordinates. -/
private theorem scaledProx_quadraticPerspective_eq_of_solution
    (γ : PosReal) (ξ : ℝ) (x p : H)
    (htest : 0 < 2 * (γ : ℝ) * ξ + ‖x‖ ^ (2 : ℕ))
    (hpos : 0 < ξ + (γ : ℝ) * (‖p‖ ^ 2 / 2))
    (hx : x - (γ : ℝ) • p = (ξ + (γ : ℝ) * (‖p‖ ^ 2 / 2)) • p) :
    Prox[γ, closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty,
      closedPerspective_mem_gammaZero halfSquaredNorm halfSquaredNorm_mem_gammaZero] (ξ, x) =
      (ξ + (γ : ℝ) * (‖p‖ ^ 2 / 2), x - (γ : ℝ) • p) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  have hprox := scaledProx_closedPerspective_eq_pair_of_conjugate_test_pos
    (halfSquaredNorm : H → Set.Ioi (⊥ : EReal)) halfSquaredNorm_mem_gammaZero γ ξ x
    effectiveDomain_halfSquaredNorm_gammaZeroConjugate (p := p)
  rw [halfSquaredNorm_gammaZeroConjugate, quadraticCoefficient_eq_coe,
    quadraticCoefficient_eq_coe, EReal.toReal_coe] at hprox
  refine hprox ?_ (by exact_mod_cast hpos)
    ⟨p, mem_subdifferential_halfSquaredNorm_iff.2 rfl, hx.symm⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  have hrew : ξ + (γ : ℝ) * (((γ : ℝ)⁻¹ * ‖x‖) ^ 2 / 2) =
      (2 * (γ : ℝ) * ξ + ‖x‖ ^ 2) / (2 * (γ : ℝ)) := by
    field_simp
  rw [hrew]
  exact_mod_cast div_pos htest (by positivity)

/-- Example 24.57 (1): if `2 γ ξ + ‖x‖² ≤ 0`, then the proximal point of the quadratic
perspective `(24.112)` at `(ξ, x)` is `(0, 0)`. -/
theorem scaledProx_quadraticPerspective_eq_zero_of_two_mul_fst_add_norm_sq_nonpos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (htest : 2 * (γ : ℝ) * ξ + ‖x‖ ^ (2 : ℕ) ≤ 0) :
    Prox[γ, closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty,
      closedPerspective_mem_gammaZero halfSquaredNorm halfSquaredNorm_mem_gammaZero] (ξ, x) =
      (0, 0) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  refine scaledProx_closedPerspective_eq_zero_of_conjugate_test_nonpos
    (halfSquaredNorm : H → Set.Ioi (⊥ : EReal)) halfSquaredNorm_mem_gammaZero γ ξ x
    effectiveDomain_halfSquaredNorm_gammaZeroConjugate ?_
  rw [halfSquaredNorm_gammaZeroConjugate, quadraticCoefficient_eq_coe, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  have hrew : ξ + (γ : ℝ) * (((γ : ℝ)⁻¹ * ‖x‖) ^ 2 / 2) =
      (2 * (γ : ℝ) * ξ + ‖x‖ ^ 2) / (2 * (γ : ℝ)) := by
    field_simp
  rw [hrew]
  exact_mod_cast div_nonpos_of_nonpos_of_nonneg htest (by positivity)

/-- Example 24.57 (2): on the positive zero-vector slice, the proximal point of the quadratic
perspective `(24.112)` is `(ξ, 0)`. -/
theorem scaledProx_quadraticPerspective_eq_self_of_zero_lt_fst_and_snd_eq_zero
    (γ : PosReal) (ξ : ℝ)
    (hξ : 0 < ξ) :
    Prox[γ, closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty,
      closedPerspective_mem_gammaZero halfSquaredNorm halfSquaredNorm_mem_gammaZero]
      (ξ, (0 : H)) =
      (ξ, 0) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  -- The solution of the inclusion is `p = 0`, with coefficient `ξ`.
  have hprox := scaledProx_quadraticPerspective_eq_of_solution γ ξ (0 : H) 0
    (by rw [norm_zero]; positivity) (by rw [norm_zero]; simpa using hξ) (by simp)
  simpa using hprox

/-- Example 24.57 (3): if `0 < 2 γ ξ + ‖x‖²`, if `x ≠ 0`, and if `p` has positive coefficient
`ξ + γ ‖p‖² / 2` and solves the Proposition 24.56 inclusion `(24.113)`, then the unique positive
solution of the depressed cubic `(24.115)` is `‖p‖`. Without positivity this fails, for example
for `γ = 1`, `ξ = -23/2`, `x = 10` and `p = -1` on `ℝ`. -/
theorem existsUnique_quadraticPerspective_cubicRoot_of_two_mul_fst_add_norm_sq_pos
    (γ : PosReal) (ξ : ℝ) (x : H)
    (htest : 0 < 2 * (γ : ℝ) * ξ + ‖x‖ ^ (2 : ℕ))
    (hx : x ≠ 0) {p : H}
    (hpos : 0 < (ξ : EReal) + ((γ : ℝ) : EReal) * (halfSquaredNorm p : EReal))
    (hp :
      x - (γ : ℝ) • p ∈
        ((((ξ : EReal) + ((γ : ℝ) : EReal) * (halfSquaredNorm p : EReal)).toReal) •
          (∂ halfSquaredNorm) p)) :
    ∃! s : Set.Ioi (0 : ℝ),
      ((s : ℝ) ^ (3 : ℕ)) + (2 * (ξ + (γ : ℝ)) / (γ : ℝ)) * (s : ℝ) -
          2 * ‖x‖ / (γ : ℝ) = 0 ∧
        (s : ℝ) = ‖p‖ := by
  have hγ : 0 < (γ : ℝ) := γ.2
  rw [quadraticCoefficient_eq_coe] at hpos hp
  rw [EReal.toReal_coe] at hp
  have hpos' : 0 < ξ + (γ : ℝ) * (‖p‖ ^ 2 / 2) := by exact_mod_cast hpos
  obtain ⟨u, hu, hxu⟩ := hp
  rw [mem_subdifferential_halfSquaredNorm_iff] at hu
  subst hu
  -- The inclusion reads `x = (γ + ξ + γ ‖p‖² / 2) p`.
  have hxeq : x = ((γ : ℝ) + (ξ + (γ : ℝ) * (‖u‖ ^ 2 / 2))) • u := by
    rw [add_smul]
    exact (add_eq_of_eq_sub' hxu).symm
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hx (by rw [hxeq, smul_zero])
  have hnorm : ‖x‖ = ((γ : ℝ) + (ξ + (γ : ℝ) * (‖u‖ ^ 2 / 2))) * ‖u‖ := by
    rw [hxeq, norm_smul, Real.norm_of_nonneg (by linarith)]
  refine ⟨⟨‖u‖, norm_pos_iff.2 hu0⟩, ⟨?_, rfl⟩, fun s hs ↦ Subtype.ext hs.2⟩
  change ‖u‖ ^ 3 + 2 * (ξ + (γ : ℝ)) / (γ : ℝ) * ‖u‖ - 2 * ‖x‖ / (γ : ℝ) = 0
  rw [hnorm]
  field_simp
  ring

/-- Example 24.57 (4): if `0 < 2 γ ξ + ‖x‖²` and if `s` is a positive solution of `(24.115)`,
then the proximal point of the quadratic perspective `(24.112)` is the pair displayed in
`(24.116)`. -/
theorem scaledProx_quadraticPerspective_eq_pair_of_unique_cubicRoot
    (γ : PosReal) (ξ : ℝ) (x : H)
    (htest : 0 < 2 * (γ : ℝ) * ξ + ‖x‖ ^ (2 : ℕ))
    (s : Set.Ioi (0 : ℝ))
    (hs :
      ((s : ℝ) ^ (3 : ℕ)) + (2 * (ξ + (γ : ℝ)) / (γ : ℝ)) * (s : ℝ) -
          2 * ‖x‖ / (γ : ℝ) = 0) :
    Prox[γ, closedPerspective halfSquaredNorm halfSquaredNorm_mem_gammaZero.2.nonempty,
      closedPerspective_mem_gammaZero halfSquaredNorm halfSquaredNorm_mem_gammaZero] (ξ, x) =
      (ξ + (γ : ℝ) * (s : ℝ) ^ (2 : ℕ) / 2,
        (1 - (γ : ℝ) * (s : ℝ) / ‖x‖) • x) := by
  have hγ : 0 < (γ : ℝ) := γ.2
  obtain ⟨s, hs0⟩ := s
  have hs0' : 0 < s := hs0
  change s ^ 3 + 2 * (ξ + (γ : ℝ)) / (γ : ℝ) * s - 2 * ‖x‖ / (γ : ℝ) = 0 at hs
  change _ = (ξ + (γ : ℝ) * s ^ 2 / 2, (1 - (γ : ℝ) * s / ‖x‖) • x)
  -- Clear the denominator in the cubic equation.
  have hcubic : s * (γ + ξ + (γ : ℝ) * (s ^ 2 / 2)) = ‖x‖ := by
    field_simp at hs
    linarith
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · -- For `x = 0` the test gives `ξ > 0`, and the cubic has no positive root.
      rw [← h0] at htest hcubic
      have hξ : 0 < ξ := by
        by_contra hξ
        nlinarith [mul_nonneg hγ.le (neg_nonneg.2 (not_lt.1 hξ))]
      have : 0 < s * (γ + ξ + (γ : ℝ) * (s ^ 2 / 2)) := by positivity
      exact absurd hcubic this.ne'
    · exact h0
  -- The coefficient `‖x‖ / s - γ` is positive, because the cubic is increasing beyond its root.
  have hpos : 0 < ξ + (γ : ℝ) * (s ^ 2 / 2) := by
    by_contra hneg
    have hle : ‖x‖ ≤ s * γ := by
      rw [← hcubic]
      exact mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hneg]) hs0'.le
    have hsq : ‖x‖ ^ 2 ≤ (s * γ) ^ 2 := pow_le_pow_left₀ hx0.le hle 2
    nlinarith [mul_nonneg hγ.le (neg_nonneg.2 (not_lt.1 hneg))]
  have hnorm : ‖(s / ‖x‖) • x‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx0.ne']
  have hresidual : x - (γ : ℝ) • (s / ‖x‖) • x = (1 - (γ : ℝ) * s / ‖x‖) • x := by
    rw [sub_smul, one_smul, smul_smul, mul_div_assoc]
  have hprox := scaledProx_quadraticPerspective_eq_of_solution γ ξ x ((s / ‖x‖) • x) htest
    (by rwa [hnorm]) (by
      rw [hresidual, hnorm, smul_smul]
      congr 1
      field_simp
      linarith)
  rw [hprox, hnorm, hresidual, ← mul_div_assoc (γ : ℝ) (s ^ 2) 2]

end QuadraticPerspectiveExample

end

end ERealFunction
