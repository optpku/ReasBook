/-
Authors: Zichen Wang, Yankun Wang
Released under Apache 2.0 license as described in the file LICENSE.
Local adaptation: Yankun Wang. The original sources are identified below.
-/

/-
Uniform-bound proof pattern: Zichen Wang, optpku/ReasBook, Apache 2.0.
Adapted from DFP_wolfe_local/ReasLib/Analysis/Asymptotics/
UniformRemainder/BigOToExplicit.lean at commit
 dac77d532d2d28352c5a2af2f9a3a3a1256be1a6.
This file specializes the positive-constant extraction to this paper's
natural-number cutoff and two-parameter bounds. No optimization theorem is assumed.
-/
import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
import UnitaryCoprimePairs_LiuLu_2026.Ch1.Notation_1_2_4
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.Prod

open Filter Asymptotics
namespace Paper

/-- The paper's explicit O-notation is exactly Mathlib's filter definition. -/
theorem source_bigO_iff {f g : ℕ → ℝ} (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    f =O[atTop] g ↔ ∃ C > 0, ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M, |f n| ≤ C * g n := by
  constructor
  · intro h
    obtain ⟨C,hC,hbound⟩ := h.exists_pos
    have hb : ∀ᶠ n in atTop, |f n| ≤ C*g n := by
      filter_upwards [hbound.bound,hg] with n hn hgn
      simpa [Real.norm_eq_abs,abs_of_nonneg hgn] using hn
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    refine ⟨C,hC,max N 1,le_max_right _ _,?_⟩
    intro n hn
    exact hN n ((le_max_left N 1).trans hn)
  · rintro ⟨C,hC,N,hN,hbound⟩
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop N,hg] with n hn hgn
    simpa [Real.norm_eq_abs,abs_of_nonneg hgn] using hbound n hn

/-- Closed proof of the original notation entry. -/
theorem source_bigO_comparison : Notation_1_2_4.BigOComparisonStatement := by
  intro f g hg
  exact source_bigO_iff hg

/-- Product-filter O bounds give one cutoff, uniform in every m>=2.
This is the two-parameter counterpart of ReasBook's positive explicit bound extraction. -/
theorem asymptoticTwo_of_uniform_isBigO (l k : ℕ) (f main : ℕ → ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      (fun z : ℕ × ℕ ↦ f z.1 z.2 - main z.1 z.2)
        =O[Filter.principal {m : ℕ | 2 ≤ m} ×ˢ (atTop : Filter ℕ)]
      (fun z : ℕ × ℕ ↦ (z.1 : ℝ)^k * (z.2 : ℝ)^(-1+ε))) :
    AsymptoticTwo l k f main := by
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := (h ε hε).exists_pos
  rcases Filter.mem_prod_iff.mp hbound.bound with ⟨s,hs,t,ht,hst⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  refine ⟨C,hC,N,?_⟩
  intro m n hm hn _ _
  have hmS : m ∈ s := hs hm
  have hb := hst (a := (m,n)) ⟨hmS,hN n hn⟩
  have hnonneg : 0 ≤ (m:ℝ)^k * (n:ℝ)^(-1+ε) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simpa only [Set.mem_setOf_eq,Real.norm_eq_abs,abs_of_nonneg hnonneg,mul_assoc] using hb

end Paper
