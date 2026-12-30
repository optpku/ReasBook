/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_3_1.ch6_sec6_3_1_example_6_23.Violation

/-! The two continuous functions at the start of Example 6.24. -/
namespace Fig68
variable {t f : ℝ}

private lemma continuous_pieces {π : ℝ → ℝ} (p : PiecewiseLinearOnInterval 0 1 π) :
    ContinuousOn π (Set.Icc 0 1) := by
  refine ContinuousOn.mono ?_ p.cover
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  exact (show Continuous (fun x => p.slope i * x + p.intercept i) by
    fun_prop).continuousOn.congr (fun x hx => p.eq_affine i x hx)

theorem gomory_two_slopes (hf : 0 < f) (h1 : f < 1) :
    ContinuousTwoSlopePiecewiseLinearOnUnitInterval (gomory_integer_function f) := by
  have ha : 0 < 1-f := by linarith
  have formula (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      gomory_integer_function f x = if x ≤ 1-f then x/(1-f) else (1-x)/f := by
    rw [← (example_6_37_eq_gomory hf h1).2,example_6_37_bar_pi_eq_fract h1]
    rcases hx1.eq_or_lt with e|e
    · rw [e,Int.fract_one,if_pos ha.le,if_neg (by linarith)]; simp
    rw [Int.fract_eq_self.mpr ⟨hx,e⟩]
  let p : PiecewiseLinearOnInterval 0 1 (gomory_integer_function f) := {
    pieces := 2
    lower := ![0,1-f]
    upper := ![1-f,1]
    slope := ![1/(1-f),-1/f]
    intercept := ![0,1/f]
    lower_le_upper := by intro i; fin_cases i <;> simp <;> linarith
    cover := by
      rintro x ⟨h,k⟩
      apply Set.mem_iUnion.mpr
      rcases le_total x (1-f) with l|l
      · exact ⟨0,h,l⟩
      exact ⟨1,l,k⟩
    eq_affine := by
      intro i x h
      fin_cases i
      · change x ∈ Set.Icc (0:ℝ) (1-f) at h
        rw [formula x h.1 (by linarith [h.2]),if_pos h.2]
        change x/(1-f) = 1/(1-f)*x+0
        ring
      change x ∈ Set.Icc (1-f) 1 at h
      rw [formula x (ha.le.trans h.1) h.2]
      change _ = -1/f*x+1/f
      split
      · have e : x = 1-f := le_antisymm (by assumption) h.1
        rw [e]; field_simp; ring
      ring }
  refine ⟨continuous_pieces p,p,1/(1-f),-1/f,?_⟩
  intro i; fin_cases i
  · exact Or.inl rfl
  exact Or.inr rfl

theorem gomory_extreme (hf : 0 < f) (h1 : f < 1) :
    pure_integer_extreme_valid_function_on_R f (gomory_integer_function f) := by
  refine two_slope_minimal_valid_function_on_R_is_extreme hf h1 ?_ (gomory_two_slopes hf h1)
  rw [← (example_6_37_eq_gomory hf h1).2]
  exact example_6_37_bar_pi_is_minimal_valid_pure_integer_function hf h1

/-- The geometry of the graph makes no minimality assumption. -/
theorem pi1_two_slopes (ht : 0 < t) (hf : t < f) (h1 : f < 1) :
    ContinuousTwoSlopePiecewiseLinearOnUnitInterval (example_6_23_pi1 t f) := by
  let a := 1-f
  let d := (t/2)/(a+t)
  have ha : 0 < a := by unfold a; linarith
  have hp := add_pos ha ht
  have hd : 0 < d := by unfold d; positivity
  have wd : a+d < 1-d := by
    have w : t/(a+t) < f := (div_lt_iff₀ hp).mpr (by
      have : a = 1-f := rfl
      nlinarith [mul_pos (sub_pos.mpr hf) ha])
    linarith [show a = 1-f from rfl,show d = (t/(a+t))/2 by unfold d; ring]
  have meet₁ : (a+t-(a+d))/t = (a+d-1/2)/a := by unfold d; field_simp; ring
  have meet₂ : (1-d-1/2)/a = (1-(1-d))/t := by unfold d; field_simp; ring
  have formula (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      example_6_23_pi1 t f x = if x ≤ a then x/a else if x ≤ a+d then (a+t-x)/t
        else if x ≤ 1-d then (x-1/2)/a else (1-x)/t := by
    rcases hx1.eq_or_lt with e|e
    · rw [e,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),
        example_6_23_pi1_apply,Int.fract_one,if_pos ha.le]
      simp
    rw [example_6_23_pi1_eq_on_Ico _ _ _ hx e,
      show 1-x+t-f = a+t-x by unfold a; ring]
  let p : PiecewiseLinearOnInterval 0 1 (example_6_23_pi1 t f) := {
    pieces := 4
    lower := ![0,a,a+d,1-d]
    upper := ![a,a+d,1-d,1]
    slope := ![1/a,-1/t,1/a,-1/t]
    intercept := ![0,(a+t)/t,-(1/2)/a,1/t]
    lower_le_upper := by intro i; fin_cases i <;> simp <;> linarith
    cover := by
      rintro x ⟨h,k⟩
      apply Set.mem_iUnion.mpr
      rcases le_total x a with l|l
      · exact ⟨0,h,l⟩
      rcases le_total x (a+d) with m|m
      · exact ⟨1,l,m⟩
      rcases le_total x (1-d) with n|n
      · exact ⟨2,m,n⟩
      exact ⟨3,n,k⟩
    eq_affine := by
      intro i x h
      fin_cases i
      · change x ∈ Set.Icc (0:ℝ) a at h
        rw [formula x h.1 (by linarith [h.2]),if_pos h.2]
        change x/a = 1/a*x+0
        ring
      · change x ∈ Set.Icc a (a+d) at h
        rw [formula x (ha.le.trans h.1) (by linarith [h.2]),if_pos h.2]
        change _ = -1/t*x+(a+t)/t
        split
        · rw [le_antisymm (by assumption : x ≤ a) h.1]; field_simp; ring
        ring
      · change x ∈ Set.Icc (a+d) (1-d) at h
        rw [formula x (by linarith [h.1]) (by linarith [h.2]),if_neg (by linarith [h.1]),
          if_pos h.2]
        change _ = 1/a*x+ -(1/2)/a
        split
        · rw [le_antisymm (by assumption : x ≤ a+d) h.1,meet₁]; ring
        ring
      change x ∈ Set.Icc (1-d) 1 at h
      rw [formula x (by linarith [h.1]) h.2,if_neg (by linarith [h.1]),
        if_neg (by linarith [h.1])]
      change _ = -1/t*x+1/t
      split
      · rw [le_antisymm (by assumption : x ≤ 1-d) h.1,meet₂]; ring
      ring }
  refine ⟨continuous_pieces p,p,1/a,-1/t,?_⟩
  intro i; fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  exact Or.inr rfl

theorem pi1_extreme_iff (ht : 0 < t) (hf : t < f) (h1 : f < 1) :
    pure_integer_extreme_valid_function_on_R f (example_6_23_pi1 t f) ↔ f ≤ 1/2+t := by
  refine ⟨fun h => (pi1_cut_iff ht hf h1).mp (fun _ hx => h.one_le_sum hx),fun small => ?_⟩
  exact two_slope_minimal_valid_function_on_R_is_extreme (ht.trans hf) h1
    (pi1_minimal ht hf h1 small) (pi1_two_slopes ht hf h1)
end Fig68
