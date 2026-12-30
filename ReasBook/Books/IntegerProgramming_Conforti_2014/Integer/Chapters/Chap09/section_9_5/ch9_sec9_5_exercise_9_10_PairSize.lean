/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_NormalForm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize

/-! Coefficient lengths for the actual two-coordinate matrix in (9.9).
A weighted sum of coefficient magnitudes does not increase under the
quotient/remainder update of Mathlib's extended Euclidean algorithm. -/
namespace FlatnessBits.NormalForm

private theorem preserve (r r' : ℕ) (s s' : ℤ) :
    r * (s' - (r' : ℤ) / r * s).natAbs + r' % r * s.natAbs ≤
      r' * s.natAbs + r * s'.natAbs := by
  have h := Int.natAbs_sub_le s' ((r' : ℤ) / r * s)
  rw [Int.natAbs_mul, ← Int.natCast_ediv, Int.natAbs_natCast] at h
  calc
    _ ≤ r * (s'.natAbs + r' / r * s.natAbs) + r' % r * s.natAbs :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = (r' % r + r * (r' / r)) * s.natAbs + r * s'.natAbs := by ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem aux_bound (r r' M : ℕ) :
    ∀ (s t s' t' : ℤ), s.natAbs ≤ M → t.natAbs ≤ M →
      s'.natAbs ≤ M → t'.natAbs ≤ M →
      r' * s.natAbs + r * s'.natAbs ≤ M → r' * t.natAbs + r * t'.natAbs ≤ M →
      (Nat.xgcdAux r s t r' s' t').2.1.natAbs ≤ M ∧
      (Nat.xgcdAux r s t r' s' t').2.2.natAbs ≤ M := by
  induction r, r' using Nat.gcd.induction with
  | H0 => exact fun _ _ _ _ _ _ hu hv _ _ ↦ ⟨hu,hv⟩
  | H1 a b h ih =>
    intro s t s' t' hs ht _ _ hu hv
    rw [Nat.xgcdAux_rec h]
    have h₁ := (preserve a b s s').trans hu
    have h₂ := (preserve a b t t').trans hv
    have get (x y : ℕ) (hb : a*x + y ≤ M) : x ≤ M := by
      have hl : 1*x ≤ a*x := Nat.mul_le_mul_right _ h
      omega
    exact ih _ _ _ _ (get _ _ h₁) (get _ _ h₂) hs ht h₁ h₂

theorem nat_coefficients (a b : ℕ) :
    (Nat.gcdA a b).natAbs ≤ max 1 (max a b) ∧
    (Nat.gcdB a b).natAbs ≤ max 1 (max a b) :=
  aux_bound a b _ 1 0 0 1 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)

theorem int_coefficients (x y : ℤ) :
    (Int.gcdA x y).natAbs ≤ max 1 (max x.natAbs y.natAbs) ∧
    (Int.gcdB x y).natAbs ≤ max 1 (max x.natAbs y.natAbs) := by
  have h := nat_coefficients x.natAbs y.natAbs
  cases x <;> cases y <;> simpa [Int.gcdA,Int.gcdB] using h

theorem pair_abs (x y : ℤ) (i j : Fin 2) :
    (pair x y i j).natAbs ≤ max 1 (max x.natAbs y.natAbs) := by
  obtain ⟨ha,hb⟩ := int_coefficients x y
  have hx := Int.natAbs_ediv_le_natAbs x (Int.gcd x y)
  have hy := Int.natAbs_ediv_le_natAbs y (Int.gcd x y)
  unfold pair
  split
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j
    · exact ha
    · change (-(y / ↑(x.gcd y))).natAbs ≤ _
      rw [Int.natAbs_neg]
      exact hy.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact hb
    · exact hx.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem pair_size_linear (x y : ℤ) (i j : Fin 2) :
    EncodingSize.integer (pair x y i j) ≤ EncodingSize.integer x + EncodingSize.integer y := by
  have h := pair_abs x y i j
  simp only [EncodingSize.integer_eq]
  rcases le_max_iff.mp h with h1|h2
  · have := Nat.size_le_size h1
    rw [Nat.size_one] at this
    omega
  · rcases le_max_iff.mp h2 with h3|h4
    · have := Nat.size_le_size h3
      omega
    · have := Nat.size_le_size h4
      omega

theorem pair_size (x y : ℤ) (i j : Fin 2) :
    EncodingSize.integer (pair x y i j) ≤
      4 * (EncodingSize.integer x + EncodingSize.integer y + 1)^2 := by
  exact (pair_size_linear x y i j).trans (by nlinarith)

end FlatnessBits.NormalForm
