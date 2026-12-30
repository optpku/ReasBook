/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSandwich

/-! Fixed-dimensional expression lengths for the determinant-based vertex tests. -/

namespace FlatnessBits.DetRowSize
open FractionExpr FractionRows DetRows Polynomial EncodingSize
variable {m n : ℕ}

private theorem system_bounds (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {s : ℕ} (h : rational_linear_system_encoding_size A b ≤ s) :
    (∀ i j, EncodingSize.rational (A i j) ≤ s) ∧
    (∀ i, EncodingSize.rational (b i) ≤ s) := by
  rw [rational_linear_system_encoding_size] at h
  constructor
  · intro i j
    have ha : rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k ↦ rationalVector (A k)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    exact (Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (A i k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (ha.trans (by omega))
  · intro i
    have hb : EncodingSize.rational (b i) ≤ rationalVector b :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (b k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem total_bound (f : Fin n → Expr) (s : ℕ)
    (h : ∀ i, weight (f i) + 2 ≤ s) : weight (total f) ≤ 4 + n * s := by
  rw [total_weight]
  apply Nat.add_le_add_left
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

/-- The determinant, all individual residuals, and the squared ellipsoid gap
share one bound, including at singular row selections. -/
theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (r : Fin n → Fin m),
    weight (denom A r) ≤ p.eval (WordSandwich.size A b C a) ∧
    (∀ e ∈ rows A b r, weight e ≤ p.eval (WordSandwich.size A b C a)) ∧
    weight (gap A b C a r) ≤ p.eval (WordSandwich.size A b C a) := by
  obtain ⟨q,hq⟩ := DetExpr.entry_bound n
  let u : Polynomial ℕ := X + q + C 7
  let t := C 4 + C n * (u + u)
  refine ⟨u + u + t + C 8 + C n * (t + t + C 4), ?_⟩
  intro m A b C a r
  let s := WordSandwich.size A b C a
  obtain ⟨hA,hb⟩ := system_bounds A b (s := s) (by unfold s WordSandwich.size; omega)
  obtain ⟨hC,ha⟩ := system_bounds C a (s := s) (by unfold s WordSandwich.size; omega)
  have hd : weight (denom A r) ≤ q.eval s :=
    hq _ _ fun i j ↦ hA (r i) j
  have hc (j : Fin n) : weight (coord A b r j) ≤ q.eval s := by
    apply hq
    intro i k
    by_cases h : k = j
    · subst k
      rw [Matrix.updateCol_self]
      exact hb (r i)
    · rw [Matrix.updateCol_ne h]
      exact hA (r i) k
  have hu : u.eval s = s + q.eval s + 7 := by simp only [u,eval_add,eval_X,eval_C]
  have ht : t.eval s = 4 + n * (u.eval s + u.eval s) := by
    simp only [t,eval_add,eval_mul,eval_C]
  have hr (i : Fin m) : weight (residual A b r i) ≤ u.eval s + u.eval s + t.eval s := by
    have hrow := total_bound (fun j ↦ Expr.mul (.lit (A i j)) (coord A b r j))
      (u.eval s + u.eval s) (by
        intro j
        have := hA i j
        have := hc j
        simp only [weight]
        omega)
    rw [← ht] at hrow
    have := hb i
    simp only [DetRows.residual,weight]
    omega
  have hs (i : Fin n) : weight (shiftedRow A b C a r i) ≤ t.eval s := by
    rw [ht]
    apply total_bound
    intro j
    have := hC i j
    have := ha j
    have := hc j
    simp only [weight]
    omega
  have hg := total_bound (fun i ↦ square (shiftedRow A b C a r i))
    (t.eval s + t.eval s + 4) (by
      intro i
      have := hs i
      simp only [square,weight]
      omega)
  simp only [eval_add,eval_mul,eval_C]
  dsimp only [s] at *
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    have := hr i
    omega
  · simp only [gap,square,weight]
    simp only [square] at hg
    omega

end FlatnessBits.DetRowSize
