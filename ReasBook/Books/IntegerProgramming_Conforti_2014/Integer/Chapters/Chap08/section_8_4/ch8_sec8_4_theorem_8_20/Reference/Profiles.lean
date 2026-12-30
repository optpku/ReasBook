/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Delta

/-! A bin packing uses finitely many nonzero pattern multiplicities.
The capacity constraint is checked on their support. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ}

abbrev Profile (m : ℕ) := (Fin m → ℕ) →₀ ℕ

def Legal (s : Fin m → ℚ) (z : Profile m) : Prop :=
  ∀ x ∈ z.support, Fits s x

def output (z : Profile m) (i : Fin m) := z.sum (fun x k => x i * k)

def bins (z : Profile m) := z.sum (fun _ k => k)

/-- The first m entries of the integer cone sum equal the demand.
Its last entry is the number of bins. Zero patterns are allowed. -/
def Pack (s : Fin m → ℚ) (a : Fin m → ℕ) (z : Profile m) : Prop :=
  Legal s z ∧ ∀ i, output z i = a i

def Optimal (s : Fin m → ℚ) (a : Fin m → ℕ) (z : Profile m) : Prop :=
  Pack s a z ∧ ∀ w, Pack s a w → bins z ≤ bins w

variable (p : CuttingStockProblem m) (x : cutting_stock_usage p.width p.stockWidth)

theorem legal : Legal (sizes p) x.patternCount := by
  intro s hs
  rw [pattern_iff]
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hs) (x.toPatternCount_apply_of_not_mem s hn)

noncomputable def restrict (z : Profile m) : cutting_stock_usage p.width p.stockWidth :=
  z.subtypeDomain (fun s => s ∈ cutting_patterns p.stockWidth p.width)

theorem restrict_extend : restrict p x.patternCount = x := by
  ext s
  exact x.toPatternCount_apply_of_mem s.val s.property

theorem extend_restrict {z : Profile m} (hz : Legal (sizes p) z) :
    (restrict p z).patternCount = z := by
  ext s
  change (restrict p z).toPatternCount s = _
  by_cases h : s ∈ cutting_patterns p.stockWidth p.width
  · rw [cutting_stock_usage.toPatternCount_apply_of_mem _ _ h]
    rfl
  · rw [cutting_stock_usage.toPatternCount_apply_of_not_mem _ _ h]
    symm
    by_contra hne
    exact h ((pattern_iff p s).mp (hz s (Finsupp.mem_support_iff.mpr hne)))

noncomputable def profileEquiv :
    cutting_stock_usage p.width p.stockWidth ≃ {z : Profile m // Legal (sizes p) z} where
  toFun y := ⟨y.patternCount,legal p y⟩
  invFun z := restrict p z.val
  left_inv := restrict_extend p
  right_inv z := Subtype.ext (extend_restrict p z.property)

theorem bins_extend : bins x.patternCount = x.objective := by
  rw [bins,Finsupp.sum,cutting_stock_usage.support_patternCount,cutting_stock_usage.objective_def]

theorem bins_restrict {z : Profile m} (hz : Legal (sizes p) z) :
    (restrict p z).objective = bins z := by
  rw [← bins_extend,extend_restrict p hz]

theorem pack_iff_exact :
    Pack (sizes p) p.demand x.patternCount ↔ ExactDemand p.demand x :=
  ⟨fun h => h.2,fun h => ⟨legal p x,h⟩⟩

theorem pack_iff_restrict (z : Profile m) :
    Pack (sizes p) p.demand z ↔
      Legal (sizes p) z ∧ ExactDemand p.demand (restrict p z) := by
  constructor
  · intro h
    refine ⟨h.1,(pack_iff_exact p _).mp ?_⟩
    rwa [extend_restrict p h.1]
  · rintro ⟨h,h'⟩
    simpa only [extend_restrict p h] using (pack_iff_exact p _).mpr h'

theorem cover_iff :
    x.Feasible p.demand ↔ ∀ i, p.demand i ≤ output x.patternCount i := by
  rw [cutting_stock_usage.feasible_iff]
  simp only [output,patternCount_sum_eq_patterns_sum]

end CuttingStockProblem.Reference
