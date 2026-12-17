/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.AnalyticStatements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The general corrected version of the paper's doubled weak-upper-triangle
formula. The literal entry41 and its counterexample remain separate. -/
namespace Paper
namespace UnitaryTriangle

/-- Reindexing the independent uniform integer coordinates from Fin n to 1..n. -/
theorem sum_fin_shift_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f (i.val+1)) = ∑ a ∈ Finset.Icc 1 n, f a := by
  apply Finset.sum_bij (fun i _ ↦ i.val+1)
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩
  · intro i hi j hj hij
    apply Fin.ext
    omega
  · intro a ha
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
    refine ⟨⟨a-1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro i hi
    rfl

/-- A symmetric finite matrix counts each off-diagonal term twice in its
square and each diagonal term once; the weak triangle includes the diagonal. -/
theorem square_sum_eq_twice_triangle_sub_diagonal (n : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, f a b) =
      2 * (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc a n, f a b) -
        ∑ a ∈ Finset.Icc 1 n, f a a := by
  classical
  let s := Finset.Icc 1 n
  have hdiag : (∑ a ∈ s, ∑ b ∈ s, if a = b then f a a else 0) = ∑ a ∈ s, f a a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [ha]
  have hswap : (∑ a ∈ s, ∑ b ∈ s, if b ≤ a then f b a else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if a ≤ b then f a b else 0 := by
    rw [Finset.sum_comm]
  have hpoint : ∀ a b, f a b + (if a = b then f a a else 0) =
      (if a ≤ b then f a b else 0) + (if b ≤ a then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [hab.le, not_le.mpr hab, ne_of_lt hab]
    · subst b
      simp
    · simp [not_le.mpr hab, hab.le, ne_of_gt hab, hf a b]
  have hsum :
      (∑ a ∈ s, ∑ b ∈ s, f a b) + (∑ a ∈ s, f a a) =
        (∑ a ∈ s, ∑ b ∈ s, if a ≤ b then f a b else 0) +
          (∑ a ∈ s, ∑ b ∈ s, if a ≤ b then f a b else 0) := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ s, (f a b + (if a = b then f a a else 0)) := by
        simp only [Finset.sum_add_distrib, hdiag]
      _ = ∑ a ∈ s, ∑ b ∈ s,
          ((if a ≤ b then f a b else 0) + (if b ≤ a then f b a else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hpoint a b
      _ = _ := by
        simp only [Finset.sum_add_distrib, hswap]
  have hupper : (∑ a ∈ s, ∑ b ∈ s, if a ≤ b then f a b else 0) =
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc a n, f a b := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hs : s.filter (fun b ↦ a ≤ b) = Finset.Icc a n := by
      ext b
      simp only [s, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hs]
  rw [hupper] at hsum
  change (∑ a ∈ s, ∑ b ∈ s, f a b) =
    2 * (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc a n, f a b) - ∑ a ∈ s, f a a
  linarith

/-- Exactly one diagonal point has unitary gcd equal to l, namely (l,l). -/
theorem unitary_diagonal_sum (l n : ℕ) (hl : 0 < l) (hln : l ≤ n) :
    (∑ a ∈ Finset.Icc 1 n,
      if pairGCD .unitary a a = l then (1:ℝ) else 0) = 1 := by
  have hlmem : l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hl, hln⟩
  calc
    _ = ∑ a ∈ Finset.Icc 1 n, if a = l then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
      change (if Nat.gcdUnitary a a = l then (1:ℝ) else 0) = _
      rw [Nat.gcdUnitary_self a ha0]
    _ = 1 := by simp [hlmem]

/-- General corrected source formula. The original entry41 is left untouched. -/
theorem pairProbability_eq_upper_sub_diagonal (l n : ℕ) (hl : 0 < l)
    (hn : 2 ≤ n) (hln : l ≤ n) :
    pairProbability .unitary l n = upperUnitaryProbability l n - 1/(n:ℝ)^2 := by
  let f : ℕ → ℕ → ℝ := fun a b ↦ if pairGCD .unitary a b = l then 1 else 0
  have hf : ∀ a b, f a b = f b a := by
    intro a b
    change (if Nat.gcdUnitary a b = l then (1:ℝ) else 0) =
      (if Nat.gcdUnitary b a = l then (1:ℝ) else 0)
    rw [Nat.gcdUnitary_comm a b]
  have hdiag : (∑ a ∈ Finset.Icc 1 n, f a a) = 1 := unitary_diagonal_sum l n hl hln
  have htri := square_sum_eq_twice_triangle_sub_diagonal n f hf
  rw [hdiag] at htri
  have hfull : (∑ a : Fin n, ∑ b : Fin n, f (a.val+1) (b.val+1)) =
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, f a b := by
    calc
      _ = ∑ a : Fin n, ∑ b ∈ Finset.Icc 1 n, f (a.val+1) b := by
        apply Finset.sum_congr rfl
        intro a ha
        exact sum_fin_shift_eq_Icc n (fun b ↦ f (a.val+1) b)
      _ = _ := sum_fin_shift_eq_Icc n (fun a ↦ ∑ b ∈ Finset.Icc 1 n, f a b)
  unfold pairProbability upperUnitaryProbability
  change (∑ a : Fin n, ∑ b : Fin n, f (a.val+1) (b.val+1)) / (n:ℝ)^2 =
    (2/(n:ℝ)^2) * (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc a n, f a b) - 1/(n:ℝ)^2
  rw [hfull, htri]
  ring

end UnitaryTriangle
end Paper
