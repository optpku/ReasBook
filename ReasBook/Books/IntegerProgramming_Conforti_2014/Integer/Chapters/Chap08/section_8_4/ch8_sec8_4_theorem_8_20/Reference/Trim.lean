/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Profiles

/-! Remove excess production one item at a time, using the exchanges
of Theorem 8.19. This works at every attainable objective value. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ} (p : CuttingStockProblem m) (x : cutting_stock_usage p.width p.stockWidth)

theorem cover_sum :
    x.Feasible p.demand ↔ ∀ i, p.demand i ≤ x.sum (fun t n => t.1 i * n) := by
  rw [cutting_stock_usage.feasible_iff]
  apply forall_congr'
  intro i
  rw [← supportWeightedSum_eq_patternsWeightedSum x i]
  rfl

theorem exact_sum :
    ExactDemand p.demand x ↔ ∀ i, x.sum (fun t n => t.1 i * n) = p.demand i := by
  unfold ExactDemand
  apply forall_congr'
  intro i
  rw [patternCount_sum_eq_patterns_sum,← supportWeightedSum_eq_patternsWeightedSum]
  rfl

/-- Even a nonminimal cover can be trimmed at *equal* cost.
If the last item of a bin is removed, the bin is kept as the zero pattern. -/
theorem trim (hx : x.Feasible p.demand) :
    ∃ y : cutting_stock_usage p.width p.stockWidth,
      ExactDemand p.demand y ∧ y.objective = x.objective := by
  classical
  generalize hk : deliveryMass x = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases he : ExactDemand p.demand x
    · exact ⟨x,he,rfl⟩
    rw [exact_sum] at he
    obtain ⟨i,hi⟩ := not_forall.mp he
    have hh := (cover_sum p x).mp hx
    have hlt := Nat.lt_of_le_of_ne (hh i) (Ne.symm hi)
    obtain ⟨s,hs,hsi⟩ := exists_mem_support_with_pos_of_coordinate_sum_pos x i
      (lt_of_le_of_lt (Nat.zero_le _) hlt)
    let y := trimmedUsage x s i hsi
    have hy : y.Feasible p.demand := by
      rw [cover_sum]
      intro j
      have ht : y.sum (fun t n => t.1 j * n) + (if j=i then 1 else 0) =
          x.sum (fun t n => t.1 j * n) := trimmedUsage_coordinateSum x hs hsi j
      by_cases h : j = i
      · subst j
        rw [if_pos rfl] at ht
        exact Nat.succ_le_succ_iff.mp (ht.symm ▸ hlt : p.demand i + 1 ≤
          y.sum (fun t n => t.1 i * n) + 1)
      · rw [if_neg h,Nat.add_zero] at ht
        rw [ht]
        exact hh j
    have hm : deliveryMass y + 1 = deliveryMass x := trimmedUsage_deliveryMass x hs hsi
    obtain ⟨z,hz,hobj⟩ := ih (deliveryMass y) (by omega) y hy rfl
    refine ⟨z,hz,hobj.trans ?_⟩
    rw [objective_eq_supportSum,objective_eq_supportSum]
    exact Nat.add_right_cancel (trimmedUsage_sum_exchange x hs hsi
      (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl))

theorem pack_of_cover (hx : x.Feasible p.demand) :
    ∃ z, Pack (sizes p) p.demand z ∧ bins z = x.objective := by
  obtain ⟨y,hy,he⟩ := trim p x hx
  exact ⟨y.patternCount,(pack_iff_exact p y).mpr hy,(bins_extend p y).trans he⟩

theorem cover_of_pack {z : Profile m} (hz : Pack (sizes p) p.demand z) :
    (restrict p z).Feasible p.demand ∧ (restrict p z).objective = bins z :=
  ⟨((pack_iff_restrict p z).mp hz).2.feasible,bins_restrict p hz.1⟩

theorem cost_iff (k : ℕ) :
    (∃ z, Pack (sizes p) p.demand z ∧ bins z = k) ↔
      ∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective = k := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨restrict p z,cover_of_pack p hz⟩
  · rintro ⟨y,hy,rfl⟩
    exact pack_of_cover p y hy

theorem budget_iff (b : ℕ) :
    (∃ z, Pack (sizes p) p.demand z ∧ bins z ≤ b) ↔
      ∃ y : cutting_stock_usage p.width p.stockWidth, y.Feasible p.demand ∧ y.objective ≤ b := by
  constructor
  · rintro ⟨z,hz,hb⟩
    have h := cover_of_pack p hz
    exact ⟨restrict p z,h.1,h.2.trans_le hb⟩
  · rintro ⟨y,hy,hb⟩
    obtain ⟨z,hz,he⟩ := pack_of_cover p y hy
    exact ⟨z,hz,he.trans_le hb⟩

end CuttingStockProblem.Reference
