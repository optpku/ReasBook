/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.CellHull

namespace CuttingStockProblem.Cells820

/-- Round all coefficients down and place the deficit on a single index.
The same rounded weights satisfy every coordinate estimate in the box. -/
theorem round_weights {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (k : ℕ) :
    ∃ b : Fin n → ℕ, ∑ j, b j = k ∧
      ∀ (v : Fin n → ℕ) (x L U : ℕ), (∀ j, L ≤ v j ∧ v j ≤ L+U) →
        (∑ j, w j * v j) = (x : ℝ) →
        ∑ j, b j * v j ≤ k*x + n*U := by
  have hn : 0 < n := by
    by_contra! he
    have : n = 0 := by omega
    subst n
    simp at hs
  let j₀ : Fin n := ⟨0,hn⟩
  let f := fun j => ⌊(k : ℝ) * w j⌋₊
  have hl (j) : (f j : ℝ) ≤ k * w j := Nat.floor_le (mul_nonneg (by positivity) (hw j))
  have h₁ : (∑ j, f j) ≤ k := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)
    rw [← Finset.mul_sum, hs, mul_one] at h
    exact_mod_cast h
  let r := k - ∑ j, f j
  have hr : r ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (Nat.lt_floor_add_one ((k : ℝ) * w j)).le)
    rw [← Finset.mul_sum, hs, mul_one, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : k ≤ (∑ j, f j) + n := by exact_mod_cast h
    unfold r
    omega
  refine ⟨fun j => f j + if j = j₀ then r else 0, ?_, ?_⟩
  · simp [Finset.sum_add_distrib, r, Nat.add_sub_of_le h₁]
  intro v x L U hv hx
  have h₂ : (∑ j, f j * v j) + k*L ≤ k*x + (∑ j, f j)*L := by
    have h : ∑ j, ((f j : ℝ) * v j + k * w j * L) ≤
        ∑ j, ((k : ℝ) * (w j * v j) + f j * (L : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have hL : (L : ℝ) ≤ v j := by exact_mod_cast (hv j).1
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hl j)) (sub_nonneg.mpr hL)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hs, mul_one, ← Finset.mul_sum, hx, ← Finset.sum_mul] at h
    exact_mod_cast h
  have he : (∑ j, f j) + r = k := Nat.add_sub_of_le h₁
  have h₃ := Nat.mul_le_mul_left r (hv j₀).2
  rw [Nat.mul_add] at h₃
  have h₄ := Nat.mul_le_mul_right U hr
  have h₅ := congrArg (· * L) he
  dsimp only at h₅
  rw [Nat.add_mul] at h₅
  simp only [Nat.add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  omega

variable {m : ℕ} (p : CuttingStockProblem m)

theorem remainder {n k : ℕ} (s : p.Roll) (a : Fin n → p.Roll) (b : Fin n → ℕ)
    (hb : ∑ j, b j = k)
    (hs : ∀ i, ∑ j, b j * vec p (a j) i ≤ (k+1) * vec p s i) :
    ∃ r : p.Roll, ∀ i,
      (∑ j, b j * vec p (a j) i) + vec p r i = (k+1) * vec p s i := by
  let v := fun i => (k+1) * vec p s i - ∑ j, b j * vec p (a j) i
  have he (i) : (∑ j, b j * vec p (a j) i) + v i = (k+1) * vec p s i :=
    Nat.add_sub_of_le (hs i)
  have hm : (∑ j, b j) * p.stockWidth + (∑ i, rate p i * v i) =
      (k+1) * p.stockWidth := by
    calc
      _ = (∑ j, b j * ∑ i, rate p i * vec p (a j) i) + ∑ i, rate p i * v i := by
          simp only [balance, Finset.sum_mul]
      _ = ∑ i, rate p i * ((∑ j, b j * vec p (a j) i) + v i) := by
          simp only [Finset.mul_sum, Nat.mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (k+1) * ∑ i, rate p i * vec p s i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [he]
          ring
      _ = _ := by rw [balance]
  rw [hb,Nat.succ_mul] at hm
  obtain ⟨r,hr⟩ := realize p v (by omega)
  exact ⟨r,by rw [hr]; exact he⟩

/-- Replace k+1 identical rolls by k copies of at most m+2 selected patterns
and one legal residual roll, preserving every output and the unused width. -/
theorem redistribute (s : p.Roll) (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → p.Roll) (b : Fin n → ℕ) (r : p.Roll),
      n ≤ m+2 ∧ (∀ j, a j ∈ anchors p) ∧ ∑ j, b j = k ∧
      ∀ i, (∑ j, b j * vec p (a j) i) + vec p r i = (k+1) * vec p s i := by
  obtain ⟨n,a,w,hn,ha,hw,hs,hx⟩ := combination p s
  obtain ⟨b,hb,hh⟩ := round_weights w hw hs k
  have hl (i : Axis m) : (∑ j, b j * vec p (a j) i) ≤ (k+1) * vec p s i := by
    let A := group p s i
    have hbox (j : Fin n) : lo (m+2) A ≤ vec p (a j) i ∧
        vec p (a j) i ≤ lo (m+2) A + (span A - 1) := by
      have hf := range_key (d := m+2) (by omega) (vec p (a j) i)
      have e : key (m+2) (vec p (a j) i) = A := congrFun (ha j).2 i
      rw [e] at hf
      exact ⟨hf.1,hf.2.1⟩
    have hr := range_key (d := m+2) (by omega) (vec p s i)
    have hbound : n * (span A - 1) ≤ vec p s i :=
      (Nat.mul_le_mul_right _ hn).trans (hr.2.2.trans hr.1)
    rw [Nat.succ_mul]
    exact (hh _ _ _ _ hbox (hx i)).trans (Nat.add_le_add_left hbound _)
  obtain ⟨r,hr⟩ := remainder p s a b hb hl
  exact ⟨n,a,b,r,hn,fun j => (ha j).1,hb,hr⟩

end CuttingStockProblem.Cells820
