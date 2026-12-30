/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Normalize

/-! Relate the parameters of the two input representations. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ} (p : CuttingStockProblem m)

theorem largest_eq :
    p.largestEntry = max p.stockWidth (Finset.univ.sup p.demand) := by
  unfold largestEntry
  rw [← max_assoc, max_eq_left (Finset.sup_le fun i _ => p.width_le_stockWidth i)]

theorem delta_formula :
    delta (sizes p) p.demand =
    max (Finset.univ.sup fun i => p.stockWidth / Nat.gcd (p.width i) p.stockWidth)
      (Finset.univ.sup p.demand) := by
  simp only [delta, denominator]

theorem delta_le : delta (sizes p) p.demand ≤ p.largestEntry := by
  rw [largest_eq]
  exact max_le_max (Finset.sup_le fun i _ => denominator_le p i) le_rfl

theorem delta_eq_zero_iff : delta (sizes p) p.demand = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hd : (sizes p i).den ≤ delta (sizes p) p.demand :=
      (Finset.le_sup (f := fun j => (sizes p j).den) (Finset.mem_univ i)).trans
        (le_max_left _ _)
    exact (sizes p i).den_pos.not_ge (h ▸ hd)
  · rintro rfl
    simp [delta]

/-- This includes empty inputs. The demand maximum may dominate the width
even if no individual size has denominator W. -/
theorem delta_eq_largest_iff :
    delta (sizes p) p.demand = p.largestEntry ↔
      p.stockWidth ≤ Finset.univ.sup p.demand ∨
        ∃ i, Nat.Coprime (p.width i) p.stockWidth := by
  constructor
  · intro he
    by_cases hd : p.stockWidth ≤ Finset.univ.sup p.demand
    · exact Or.inl hd
    right
    have hn : m ≠ 0 := by
      intro hm
      have hl := (delta_eq_zero_iff p).mpr hm
      rw [he,largest_eq] at hl
      omega
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0,Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ (fun i => (sizes p i).den)
    refine ⟨i,(denominator_eq_iff p i).mp ?_⟩
    rw [delta,largest_eq,hi] at he
    omega
  · intro h
    apply le_antisymm (delta_le p)
    rw [largest_eq,delta]
    refine max_le ?_ (le_max_right _ _)
    rcases h with h | ⟨i,hi⟩
    · exact h.trans (le_max_right _ _)
    · have ht := Finset.le_sup (f := fun j => (sizes p j).den) (Finset.mem_univ i)
      dsimp only at ht
      rw [(denominator_eq_iff p i).mpr hi] at ht
      exact ht.trans (le_max_left _ _)

/-- With a nonempty index set, keeping W as the *unreduced* denominator
on every input coordinate gives precisely the book parameter. -/
theorem raw_max (hm : 0 < m) :
    max (Finset.univ.sup fun _ : Fin m => p.stockWidth) (Finset.univ.sup p.demand) =
      p.largestEntry := by
  rw [largest_eq]
  congr 1
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun _ => p.stockWidth) (Finset.mem_univ ⟨0,hm⟩))

theorem log_le :
    cutting_stock_log_factor (delta (sizes p) p.demand) ≤
      cutting_stock_log_factor p.largestEntry := by
  apply Nat.succ_le_succ
  exact (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
    ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_succ (delta_le p)))

/-- The natural input parameter can be arbitrarily large at fixed reduced data. -/
def scaled (k : ℕ) : CuttingStockProblem 1 :=
  ⟨fun _ => k+1,k+1,fun _ => 1,fun _ => Nat.succ_pos _,fun _ => le_rfl⟩

theorem scaled_params (k : ℕ) :
    sizes (scaled k) = (fun _ => 1) ∧ delta (sizes (scaled k)) (scaled k).demand = 1 ∧
      (scaled k).largestEntry = k+1 := by
  have h : sizes (scaled k) = (fun _ => 1) := by
    funext i
    exact div_self (show ((k+1 : ℕ) : ℚ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
  rw [h,largest_eq]
  simp [delta,scaled,Finset.univ_unique]

theorem empty_params (q : CuttingStockProblem 0) :
    delta (sizes q) q.demand = 0 ∧ q.largestEntry = q.stockWidth := by
  simp [delta,largest_eq]

end CuttingStockProblem.Reference
