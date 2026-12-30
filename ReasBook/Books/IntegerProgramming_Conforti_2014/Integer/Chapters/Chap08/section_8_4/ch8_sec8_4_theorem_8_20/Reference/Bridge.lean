/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Cone

/-! Entry point for the input and solution correspondence for [171].
No assumption about algorithms or their running time is required. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ} (p : CuttingStockProblem m)

theorem numerator (i : Fin m) :
    (sizes p i).num = ((p.width i / Nat.gcd (p.width i) p.stockWidth : ℕ) : ℤ) := by
  have h : (0 : ℤ) < p.stockWidth := by exact_mod_cast stock_pos p i
  unfold sizes
  rw [← Int.cast_natCast, ← Int.cast_natCast (R := ℚ) p.stockWidth,
    ← Rat.divInt_eq_div, Rat.num_divInt, Int.sign_eq_one_of_pos h]
  simp [Int.gcd,Nat.gcd_comm,Int.natCast_ediv]

theorem entries (i : Fin m) :
    0 < (sizes p i).num ∧ (sizes p i).num.natAbs ≤ (sizes p i).den ∧
    (sizes p i).den ≤ delta (sizes p) p.demand ∧ p.demand i ≤ delta (sizes p) p.demand := by
  refine ⟨?_,?_,(Finset.le_sup (f := fun j => (sizes p j).den) (Finset.mem_univ i)).trans
    (le_max_left _ _),(Finset.le_sup (f := p.demand) (Finset.mem_univ i)).trans
    (le_max_right _ _)⟩
  · rw [numerator]
    exact_mod_cast Nat.div_pos
      (Nat.le_of_dvd (p.width_pos i) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (p.width_pos i))
  · rw [numerator,denominator,Int.natAbs_natCast]
    exact Nat.div_le_div_right (p.width_le_stockWidth i)

/-- The canonical denominator divides any denominator used to encode
the very same rational size, even if the fraction is not reduced. -/
theorem denominator_min (i : Fin m) (n d : ℕ)
    (h : sizes p i = (n : ℚ) / d) : (sizes p i).den ∣ d := by
  rw [h,← Int.cast_natCast,← Int.cast_natCast (R := ℚ) d,← Rat.divInt_eq_div]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd n d)

theorem delta_min (n d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (h : ∀ i, sizes p i = (n i : ℚ) / d i) :
    delta (sizes p) p.demand ≤ max (Finset.univ.sup d) (Finset.univ.sup p.demand) := by
  refine max_le_max (Finset.sup_le fun i hi => ?_) le_rfl
  exact (Nat.le_of_dvd (hd i) (denominator_min p i _ _ (h i))).trans
    (Finset.le_sup (f := d) hi)

/-- The unit-bin input has the same dimension and multiplicities.
For every budget, the reference cone test and the book covering test agree.
An exact optimal witness on either side gives the other without changing cost. -/
theorem bridge :
    (∀ i, sizes p i ∈ Set.Icc (0 : ℚ) 1) ∧
    delta (sizes p) p.demand ≤ p.largestEntry ∧
    (∀ x, Fits (sizes p) x ↔ x ∈ cutting_patterns p.stockWidth p.width) ∧
    (∀ b, (intCone (sizes p) ∩ Q p.demand b).Nonempty ↔
      ∃ x : cutting_stock_usage p.width p.stockWidth, x.Feasible p.demand ∧ x.objective ≤ b) ∧
    (∃ z, Optimal (sizes p) p.demand z) ∧
    (∀ k, (∃ z, Optimal (sizes p) p.demand z ∧ bins z = k) ↔
      ∃ x : cutting_stock_usage p.width p.stockWidth, x.IsOptimal p.demand ∧ x.objective = k) :=
  ⟨fun i => ⟨(sizes_range p i).1.le,(sizes_range p i).2⟩,delta_le p,pattern_iff p,
    cone_budget_iff p,exists_optimal p,optimal_value_iff p⟩

end CuttingStockProblem.Reference
