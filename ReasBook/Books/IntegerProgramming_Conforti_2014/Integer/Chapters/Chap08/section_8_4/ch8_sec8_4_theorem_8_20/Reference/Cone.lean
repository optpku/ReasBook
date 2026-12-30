/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Optimal

/-! The sets P and Q immediately below Theorem 2 on p. 3 of [171].
Both sets are in the nonnegative orthant, so their integral points can
be represented using natural tuples. No cone algorithm is invoked. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ}

abbrev Point (m : ℕ) := (Fin m → ℕ) × ℕ

def P (s : Fin m → ℚ) : Set (Point m) :=
  {y | y.2 = 1 ∧ (∑ i, (s i : ℝ) * y.1 i) ≤ 1}

def Q (a : Fin m → ℕ) (b : ℕ) : Set (Point m) :=
  {y | y.1 = a ∧ y.2 ≤ b}

theorem mem_P (s : Fin m → ℚ) (y : Point m) :
    y ∈ P s ↔ ∃ x, y = (x,1) ∧ Fits s x := by
  rcases y with ⟨x,k⟩
  simp only [P,Set.mem_setOf_eq,Prod.mk.injEq,Fits]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨x,⟨rfl,rfl⟩,by exact_mod_cast h⟩
  · rintro ⟨_,⟨rfl,rfl⟩,h⟩
    exact ⟨rfl,by exact_mod_cast h⟩

/-- Multiplicities indexed by x, the unique label of (x,1). -/
def point (z : Profile m) : Point m :=
  z.sum (fun x n => n • (x, (1 : ℕ)))

theorem point_eq (z : Profile m) : point z = (output z, bins z) := by
  apply Prod.ext
  · funext i
    simp [point,output,Finsupp.sum,Prod.fst_sum,Finset.sum_apply,smul_eq_mul,mul_comm]
  · simp [point,bins,Finsupp.sum,Prod.snd_sum,smul_eq_mul]

def intCone (s : Fin m → ℚ) : Set (Point m) :=
  {y | ∃ z : Profile m, (∀ x ∈ z.support, (x,1) ∈ P s) ∧ point z = y}

theorem mem_cone (s : Fin m → ℚ) (a : Fin m → ℕ) (k : ℕ) :
    (a,k) ∈ intCone s ↔ ∃ z, Pack s a z ∧ bins z = k := by
  simp only [intCone,Set.mem_setOf_eq,mem_P,Prod.mk.injEq,point_eq,Pack,Legal]
  simp [funext_iff,and_assoc]

theorem cone_cost_iff (p : CuttingStockProblem m) (k : ℕ) :
    (p.demand,k) ∈ intCone (sizes p) ↔
    ∃ x : cutting_stock_usage p.width p.stockWidth, x.Feasible p.demand ∧ x.objective = k :=
  (mem_cone _ _ _).trans (cost_iff p k)

theorem cone_budget_iff (p : CuttingStockProblem m) (b : ℕ) :
    (intCone (sizes p) ∩ Q p.demand b).Nonempty ↔
    ∃ x : cutting_stock_usage p.width p.stockWidth, x.Feasible p.demand ∧ x.objective ≤ b := by
  constructor
  · rintro ⟨⟨a,k⟩,h,hq⟩
    change a = p.demand ∧ k ≤ b at hq
    rw [hq.1] at h
    obtain ⟨x,hx,he⟩ := (cone_cost_iff p k).mp h
    exact ⟨x,hx,he.trans_le hq.2⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨(p.demand,x.objective),(cone_cost_iff p _).mpr ⟨x,hx,rfl⟩,rfl,hb⟩

end CuttingStockProblem.Reference
