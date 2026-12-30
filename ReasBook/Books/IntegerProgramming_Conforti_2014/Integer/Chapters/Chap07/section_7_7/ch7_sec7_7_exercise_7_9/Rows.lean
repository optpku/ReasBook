/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Certificate
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_2.ch5_sec5_2_definition_5_2_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_2.ch5_sec5_2_definition_5_2_extra_2

/-! Matrix form of the original relaxation. The first row is a, then
the unit rows for x ≤ 1 and their negatives for x ≥ 0. -/
noncomputable section
namespace Exercise79
open scoped Matrix
variable {n : ℕ}

def pack (α : ℝ) (u v : Fin n → ℝ) : Fin (n+n+1) → ℝ :=
  Fin.cons α (Fin.append u v)

def rows (a : Fin n → ℝ) : Matrix (Fin (n+n+1)) (Fin n) ℝ :=
  Matrix.of (Fin.cons a (Fin.append (fun i => Pi.single i 1) (fun i => Pi.single i (-1))))

def rhs (n : ℕ) (b : ℝ) := pack b (fun _ : Fin n => 1) 0

lemma pack_nonneg {α : ℝ} {u v : Fin n → ℝ}
    (h : 0 ≤ α) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ pack α u v i := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_add]
  simpa only [pack,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right] using
    And.intro h (And.intro hu hv)

lemma pack_rhs (α : ℝ) (u v : Fin n → ℝ) (b : ℝ) :
    pack α u v ⬝ᵥ rhs n b = α*b + ∑ i, u i := by
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_add]
  simp only [rhs,pack,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right]
  simp

lemma pack_rows (α : ℝ) (u v a : Fin n → ℝ) :
    pack α u v ᵥ* rows a = fun j => α * a j + u j - v j := by
  funext j
  rw [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_add]
  simp only [rows,Matrix.of_apply,pack,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right]
  simp [Pi.single_apply,sub_eq_add_neg,add_assoc]

theorem rows_iff (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    rows a *ᵥ x ≤ rhs n b ↔ a ⬝ᵥ x ≤ b ∧ (∀ j, x j ≤ 1) ∧ ∀ j, 0 ≤ x j := by
  change (∀ i, rows a i ⬝ᵥ x ≤ rhs n b i) ↔ _
  rw [Fin.forall_fin_succ,Fin.forall_fin_add]
  simp only [rows,rhs,pack,dotProduct,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    Fin.append_left,Fin.append_right]
  simp [Pi.single_apply]

def normal (E : Finset (Fin n)) (j : Fin n) : ℤ := if j ∈ E then 1 else 0

lemma cast_normal (E : Finset (Fin n)) (j : Fin n) :
    (normal E j : ℝ) = cover_indicator E j := by simp [normal,cover_indicator]

def cut (E C : Finset (Fin n)) (h : E.Nonempty) : Split (Finset.univ : Finset (Fin n)) where
  π := normal E
  π0 := (C.card : ℤ)-1
  nonzero := by
    obtain ⟨i,hi⟩ := h
    intro he
    have := congrFun he i
    simp [normal,hi] at this
  zero_on_continuous := by simp

lemma cut_dot (E C : Finset (Fin n)) (h : E.Nonempty) (x : Fin n → ℝ) :
    split_dot (cut E C h) x = E.sum x := by
  rw [split_dot_eq_sum,← coverIndicator_dot_eq_sum E x]
  simp only [cut,cast_normal,dotProduct]

lemma cut_rhs (E C : Finset (Fin n)) (h : E.Nonempty) :
    ((cut E C h).π0 : ℝ) = cover_inequality_rhs C := by
  simp [cut,cover_inequality_rhs]

/-- An actual Chapter 5 multiplier, including all 2n+1 real rows. -/
theorem multiplier (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha : ∀ i, 0 < a i) (hb : 0 ≤ b)
    (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b) :
    ∃ u, IsChvatalMultiplier (rows a) Finset.univ u ∧
      u ᵥ* rows a = cover_indicator (extended_cover_real a C) ∧
      ⌊u ⬝ᵥ rhs n b⌋ = (C.card : ℤ)-1 := by
  obtain ⟨α,u,v,hα,hu,hv,he,hf⟩ := certificate a b C ha hb hc
  have eq := (pack_rows α u v a).trans he
  refine ⟨pack α u v,⟨pack_nonneg hα hu hv,?_,by simp⟩,eq,by rwa [pack_rhs]⟩
  intro j _
  rw [eq]
  exact ⟨_,(cast_normal _ _).symm⟩

end Exercise79
end
