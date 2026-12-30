/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-- The fractional cut for a tableau row x + u/d - (k/d)v = q + r/d,
in integer units. The fractional coefficients are 1/d and (d-k)/d.
The right-hand fractional part is r/d. -/
theorem gomory_two_slacks {x u v d k q r : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : 0 < k) (hkd : k < d) (_hr : 0 < r) (hrd : r < d)
    (row : d*x + u - k*v = d*q + r) : r ≤ u + (d-k)*v := by
  have hnonneg : 0 ≤ u + (d-k)*v :=
    add_nonneg hu (mul_nonneg (sub_nonneg.mpr hkd.le) hv)
  have hfloor : x-v ≤ q := by
    by_contra! h
    have hl := mul_le_mul_of_nonneg_left (show q+1 ≤ x-v by omega)
      (show 0 ≤ d by omega)
    linarith
  have hl := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ d by omega)
  linarith

namespace Exercise1_6

/-- The starting relaxation after Cuts 1 and 2 on page 15. -/
def stage2 (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ -x+y ≤ 2 ∧ 8*x+2*y ≤ 17 ∧ y ≤ 3 ∧ x+y ≤ 4

def stage3 (x y : ℝ) := stage2 x y ∧ 2*x+y ≤ 5
def stage4 (x y : ℝ) := stage3 x y ∧ 3*x+y ≤ 6

def Opt (P : ℝ → ℝ → Prop) (a b v : ℝ) :=
  P a b ∧ 5.5*a + 2.1*b = v ∧ ∀ x y, P x y → 5.5*x + 2.1*y ≤ v

theorem lp2 : Opt stage2 1.5 2.5 13.5 := by
  refine ⟨by norm_num [stage2], by norm_num, ?_⟩
  rintro x y ⟨_, _, _, h, _, k⟩
  linarith

theorem lp3 : Opt stage3 1.75 1.5 12.775 ∧ ¬ stage3 1.5 2.5 := by
  refine ⟨⟨by norm_num [stage3, stage2], by norm_num, ?_⟩, by norm_num [stage3]⟩
  rintro x y ⟨⟨_, _, _, h, _, _⟩, k⟩
  linarith

theorem lp4 : Opt stage4 1 3 11.8 ∧ ¬ stage4 1.75 1.5 := by
  refine ⟨⟨by norm_num [stage4, stage3, stage2], by norm_num, ?_⟩, by norm_num [stage4]⟩
  rintro x y ⟨⟨⟨_, _, _, _, h, _⟩, _⟩, k⟩
  linarith

/-- Start at the original integer constraints. Recover both printed cuts
and continue from the two optimal tableaus using x₁ as the basic row. -/
theorem cuts (x y : ℤ) (h : -x+y ≤ 2) (k : 8*x+2*y ≤ 17) :
    y ≤ 3 ∧ x+y ≤ 4 ∧ 2*x+y ≤ 5 ∧ 3*x+y ≤ 6 := by
  let u := 17-8*x-2*y
  have hu : 0 ≤ u := by unfold u; linarith
  have h1 : y ≤ 3 := by omega
  have h2 : x+y ≤ 4 := by
    have fr := gomory_two_slacks (x := x) (d := 8) (k := 2) (q := 1) (r := 3)
      hu (show 0 ≤ 3-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold u; ring)
    unfold u at fr
    linarith
  have h3 : 2*x+y ≤ 5 := by
    have fr := gomory_two_slacks (x := x) (d := 6) (k := 2) (q := 1) (r := 3)
      hu (show 0 ≤ 4-x-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold u; ring)
    unfold u at fr
    linarith
  have h4 : 3*x+y ≤ 6 := by
    have fr := gomory_two_slacks (x := x) (d := 4) (k := 2) (q := 1) (r := 3)
      hu (show 0 ≤ 5-2*x-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold u; ring)
    unfold u at fr
    linarith
  exact ⟨h1, h2, h3, h4⟩

theorem optimum :
    (0 ≤ (1:ℤ) ∧ 0 ≤ (3:ℤ) ∧ -(1:ℤ)+3 ≤ 2 ∧ 8*(1:ℤ)+2*3 ≤ 17) ∧
    (5.5:ℝ)*1+2.1*3 = 11.8 ∧
    ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → -x+y ≤ 2 → 8*x+2*y ≤ 17 →
      (5.5:ℝ)*x + 2.1*y ≤ 11.8 := by
  refine ⟨by decide, lp4.1.2.1, ?_⟩
  intro x y hx hy h k
  obtain ⟨h1, h2, h3, h4⟩ := cuts x y h k
  exact lp4.1.2.2 x y ⟨⟨⟨by exact_mod_cast hx, by exact_mod_cast hy,
    by exact_mod_cast h, by exact_mod_cast k, by exact_mod_cast h1, by exact_mod_cast h2⟩,
    by exact_mod_cast h3⟩, by exact_mod_cast h4⟩

end Exercise1_6
