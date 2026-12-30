/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_10
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_2_theorem_2_2

namespace WheelPacking

open CliqueRows

/-- Check a proposed list of clique-matrix row supports using only finite tests. -/
theorem certify {m k n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (B : Fin k → Finset (Fin n))
    (h0 : ∃ _i : Fin k, True)
    (ha : ∀ i j, B i ⊆ B j → B i = B j)
    (hc : ∀ v, ∃ i, v ∈ B i)
    (ht : ∀ i j l, ∃ r, B i ∩ B j ∪ B i ∩ B l ∪ B j ∩ B l ⊆ B r)
    (hg : ∀ u v, u ≠ v → ((∃ i, A i u = true ∧ A i v = true) ↔
      ∃ i, u ∈ B i ∧ v ∈ B i)) :
    (A.intersectionGraph.maximalCliques : Set (Finset (Fin n))) = Set.range B := by
  have eq : A.intersectionGraph = graph (Set.range B) := by
    ext u v
    rw [Matrix.intersectionGraph_adj_iff,adj]
    apply and_congr_right
    intro ne
    rw [hg _ _ ne]
    simp
  have h : Clutter.IsClutterOn Finset.univ (Set.range B) := by
    refine ⟨fun _ _ => Finset.subset_univ _,?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne sub
    exact ne (ha i j sub)
  rw [eq]
  apply Eq.symm
  apply (exercise_2_10 _ h).mpr
  obtain ⟨i,_⟩ := h0
  refine ⟨⟨B i,i,rfl⟩,?_,?_⟩
  · intro v
    obtain ⟨j,hj⟩ := hc v
    exact ⟨B j,⟨j,rfl⟩,hj⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩
    obtain ⟨j,hj⟩ := ht a b c
    exact ⟨B j,⟨j,rfl⟩,hj⟩

/-- Five rim edges followed by five spokes of the wheel. -/
def edges : Fin 10 → Finset (Fin 6) :=
  ![{0,1},{1,2},{2,3},{3,4},{4,0},{0,5},{1,5},{2,5},{3,5},{4,5}]

def A : Matrix (Fin 10) (Fin 6) Bool := fun i v => decide (v ∈ edges i)

def B : Fin 5 → Finset (Fin 6) :=
  ![{0,1,5},{1,2,5},{2,3,5},{3,4,5},{4,0,5}]

theorem wheel (u v : Fin 6) : A.intersectionGraph.Adj u v ↔
    u ≠ v ∧ ∃ i, u ∈ edges i ∧ v ∈ edges i := by
  rw [Matrix.intersectionGraph_adj_iff]
  simp [A]

set_option maxRecDepth 4000 in
theorem exercise_2_8_cliques :
    (A.intersectionGraph.maximalCliques : Set (Finset (Fin 6))) = Set.range B := by
  apply certify A B <;> decide +kernel

def stronger (x : Fin 6 → ℤ) :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, (B i).sum x ≤ 1) ∧ ∑ i, x i ≤ 2

theorem exercise_2_8_integer (x : Fin 6 → ℤ) :
    x ∈ A.setPackingFamily ↔ stronger x := by
  rw [(Matrix.theorem_2_2 A).1, SimpleGraph.mem_maximalCliqueConstraintFamily_iff]
  have h : ∀ K, K ∈ A.intersectionGraph.maximalCliques ↔ ∃ j, B j = K := by
    intro K
    rw [← Finset.mem_coe,exercise_2_8_cliques]
    rfl
  simp only [h,forall_exists_index,stronger]
  constructor
  · rintro ⟨hx,hb⟩
    refine ⟨hx,fun i => hb _ i rfl,?_⟩
    have rows : ∀ i : Fin 5, (B i).sum x ≤ 1 := fun i => hb _ i rfl
    simp +decide [Fin.forall_fin_succ,B,Finset.sum_insert] at rows
    simp [Fin.sum_univ_succ]
    have := hx 5
    omega
  · rintro ⟨hx,hb,_⟩
    exact ⟨hx,fun K i e => e ▸ hb i⟩

theorem exercise_2_8_strict :
    ∃ x : Fin 6 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, (B i).sum x ≤ 1) ∧ 2 < ∑ i, x i := by
  refine ⟨![1/2,1/2,1/2,1/2,1/2,0],?_,?_,by norm_num [Fin.sum_univ_succ]⟩
  · intro i; fin_cases i <;> norm_num [Set.mem_Icc]
  · intro i; fin_cases i <;> simp +decide [B,Finset.sum_insert] <;> norm_num

end WheelPacking
