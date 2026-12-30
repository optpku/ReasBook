/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Trim

/-! Conversion of actual optimizers, not just decision instances. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ} (p : CuttingStockProblem m)

theorem optimal_iff (x : cutting_stock_usage p.width p.stockWidth) :
    Optimal (sizes p) p.demand x.patternCount ↔
      ExactDemand p.demand x ∧ x.IsOptimal p.demand := by
  rw [Optimal,pack_iff_exact,bins_extend]
  refine and_congr_right fun hx => ⟨fun h => ⟨hx.feasible,?_⟩,?_⟩
  · intro y hy
    obtain ⟨w,hw,he⟩ := pack_of_cover p y hy
    exact (h w hw).trans_eq he
  · intro h w hw
    have hy := cover_of_pack p hw
    exact (h.2 _ hy.1).trans_eq hy.2

theorem optimal_restrict_iff (z : Profile m) :
    Optimal (sizes p) p.demand z ↔ Legal (sizes p) z ∧
      ExactDemand p.demand (restrict p z) ∧ (restrict p z).IsOptimal p.demand := by
  rw [← optimal_iff]
  constructor
  · intro h
    exact ⟨h.1.1,by rwa [extend_restrict p h.1.1]⟩
  · rintro ⟨hz,h⟩
    rwa [extend_restrict p hz] at h

/-- There is a bijection with the *exact* optimal usages only.
An optimal covering usage may overproduce. -/
noncomputable def optimalEquiv :
    {z : Profile m // Optimal (sizes p) p.demand z} ≃
    {x : cutting_stock_usage p.width p.stockWidth //
      ExactDemand p.demand x ∧ x.IsOptimal p.demand} where
  toFun z := ⟨restrict p z.val,((optimal_restrict_iff p _).mp z.property).2⟩
  invFun x := ⟨x.val.patternCount,(optimal_iff p _).mpr x.property⟩
  left_inv z := Subtype.ext (extend_restrict p z.property.1.1)
  right_inv x := Subtype.ext (restrict_extend p x.val)

theorem of_optimal_cover (x : cutting_stock_usage p.width p.stockWidth)
    (hx : x.IsOptimal p.demand) :
    ∃ z, Optimal (sizes p) p.demand z ∧ bins z = x.objective := by
  obtain ⟨z,hz,he⟩ := pack_of_cover p x hx.1
  refine ⟨z,⟨hz,?_⟩,he⟩
  intro w hw
  have hy := cover_of_pack p hw
  rw [he,← hy.2]
  exact hx.2 _ hy.1

theorem optimal_value_iff (k : ℕ) :
    (∃ z, Optimal (sizes p) p.demand z ∧ bins z = k) ↔
      ∃ x : cutting_stock_usage p.width p.stockWidth, x.IsOptimal p.demand ∧ x.objective = k := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨restrict p z,((optimal_restrict_iff p z).mp hz).2.2,bins_restrict p hz.1.1⟩
  · rintro ⟨x,hx,rfl⟩
    exact of_optimal_cover p x hx

theorem exists_optimal :
    ∃ z, Optimal (sizes p) p.demand z := by
  obtain ⟨x,hx,he⟩ :=
    existsExactOptimalUsage p.width p.stockWidth p.demand p.width_le_stockWidth
  exact ⟨x.patternCount,(optimal_iff p x).mpr ⟨he,hx⟩⟩

/-- Every pair of minimizers (including a possibly inexact cover) has equal cost. -/
theorem same_value {z : Profile m} (hz : Optimal (sizes p) p.demand z)
    {x : cutting_stock_usage p.width p.stockWidth} (hx : x.IsOptimal p.demand) :
    bins z = x.objective := by
  obtain ⟨w,hw,he⟩ := of_optimal_cover p x hx
  exact (le_antisymm (hz.2 w hw.1) (hw.2 z hz.1)).trans he

theorem zero_value_iff :
    (∃ z, Optimal (sizes p) p.demand z ∧ bins z = 0) ↔ ∀ i, p.demand i = 0 := by
  constructor
  · rintro ⟨z,hz,hb⟩ i
    have he : z = 0 := by
      ext s
      by_cases h : z s = 0
      · exact h
      have hle : z s ≤ bins z :=
        Finset.single_le_sum (f := fun t => z t) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h)
      exact le_antisymm (hle.trans_eq hb) (Nat.zero_le _)
    rw [← hz.1.2 i, he]
    simp [output]
  · intro h
    refine ⟨0,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · simp [Legal]
    · simp [output,h]
    · simp [bins]
    · simp [bins]

theorem no_items (hm : m = 0) :
    (∃ z, Optimal (sizes p) p.demand z ∧ bins z = 0) ∧
    (∃ x : cutting_stock_usage p.width p.stockWidth,
      x.IsOptimal p.demand ∧ x.objective = 0) := by
  rw [← optimal_value_iff,zero_value_iff]
  subst m
  simp

theorem stock_zero (hw : p.stockWidth = 0) :
    m = 0 ∧ delta (sizes p) p.demand = 0 ∧ p.largestEntry = 0 ∧
    (∃ z, Optimal (sizes p) p.demand z ∧ bins z = 0) ∧
    (∃ x : cutting_stock_usage p.width p.stockWidth,
      x.IsOptimal p.demand ∧ x.objective = 0) := by
  have h := no_types p hw
  refine ⟨h,(delta_eq_zero_iff p).mpr h,?_,no_items p h⟩
  subst m
  exact (empty_params p).2.trans hw

end CuttingStockProblem.Reference
