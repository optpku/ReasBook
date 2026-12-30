/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrefixGram

/-! A single polynomial for the arithmetic of the rational table, even
when the dimension is not fixed. The auxiliary Gram system only bounds
bit lengths; its inverse is not evaluated by the table program. -/
namespace FlatnessBits.TableUniform
open Conforti96.RationalOrthogonal EncodingSize Polynomial
open ScanUniform (sum_le component)
open WordTableLimit (size entry)
open scoped Matrix
variable {n k : ℕ}

theorem dimension (T : Table n) : n ≤ size T := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact (vector_size_ge (T 0)).trans (entry T 0)

theorem dot (T : Table n) (i j : Fin n) :
    EncodingSize.rational (T i ⬝ᵥ T j) ≤ 2 * (4 + 10 * size T) := by
  have hi := entry T i
  have hj := entry T j
  have hn := dimension T
  exact (VertexLength.dot_size _ _).trans (by omega)

theorem coordinates_size : ∃ p : Polynomial ℕ, ∀ {n k : ℕ} (T : Table n)
    (j : Fin n) (r : Fin k → Fin n), k ≤ n → IsUnit (PrefixGram.system (T ∘ r)).det →
    rationalVector (VertexTest.candidate (PrefixGram.system (T ∘ r))
      (PrefixGram.rhs (T ∘ r) (T j)) id) ≤ p.eval (size T) := by
  obtain ⟨p,hp⟩ := VertexLength.polynomial
  let w : Polynomial ℕ := X * (2 * (4 + 10 * X))
  refine ⟨p.comp (X + (X*w + w)), ?_⟩
  intro n k T j r hk hu
  have hn := hk.trans (dimension T)
  have h (i : Fin k) : rationalVector (PrefixGram.system (T ∘ r) i) ≤ w.eval (size T) := by
    simp only [w, eval_mul, eval_add, eval_X, eval_ofNat]
    rw [rationalVector_eq_sum]
    exact sum_le _ hn fun l ↦ dot T (r i) (r l)
  have hb : rationalVector (PrefixGram.rhs (T ∘ r) (T j)) ≤ w.eval (size T) := by
    simp only [w, eval_mul, eval_add, eval_X, eval_ofNat]
    rw [rationalVector_eq_sum]
    exact sum_le _ hn fun i ↦ dot T (r i) j
  rw [eval_comp, eval_add, eval_X, eval_add, eval_mul, eval_X]
  exact (hp _ _ id (by rw [Matrix.submatrix_id_id]; exact hu)).trans
    (evalMono p (Nat.add_le_add hn (Nat.add_le_add (sum_le _ hn h) hb)))

theorem remainder_size (T : Table n) (j : Fin n) (r : Fin k → Fin n) (hk : k ≤ n)
    (a : Fin k → ℚ) :
    rationalVector (PrefixGram.remainder (T ∘ r) (T j) a) ≤
      size T * (2 * (size T + 2 * (4 + rationalVector a + size T * size T + 8 * size T) + 6)) := by
  have hn := dimension T
  rw [rationalVector_eq_sum]
  apply sum_le _ hn
  intro i
  let v := fun l ↦ T (r l) i
  have hv : rationalVector v ≤ size T * size T := by
    rw [rationalVector_eq_sum]
    exact sum_le _ (hk.trans hn) fun l ↦ (component (T (r l)) i).trans (entry T _)
  have h := VertexLength.dot_size a v
  have ht := (component (T j) i).trans (entry T _)
  have e : PrefixGram.remainder (T ∘ r) (T j) a i = T j i - a ⬝ᵥ v := by
    simp [PrefixGram.remainder, Finset.sum_apply, dotProduct, v]
  rw [e]
  refine (VertexLength.reduced_size (.sub (.lit (T j i)) (.lit (a ⬝ᵥ v)))).trans ?_
  simp only [FractionExpr.weight]
  omega

theorem untouched (T : Table n) (m : ℕ) (j : Fin n) (hj : m ≤ j.val) : table T m j = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : m < n := by omega
    have e : j ≠ ⟨m,h⟩ := by intro he; have := congrArg Fin.val he; simp at this; omega
    simp only [table, dif_pos h, Function.update_of_ne e]
    exact ih (by omega)

theorem prefix_size : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (T : Table n) (m : ℕ),
    size (table T m) ≤ p.eval (size T) := by
  obtain ⟨q,hq⟩ := coordinates_size
  let w : Polynomial ℕ := X * (2 * (X + 2 * (4 + q + X * X + 8 * X) + 6))
  refine ⟨X * (2*X + w), ?_⟩
  intro n T m
  have hn := dimension T
  simp only [eval_mul, eval_add, eval_ofNat, eval_X]
  apply sum_le _ hn
  intro j
  by_cases hj : j.val < m
  · obtain ⟨k,r,hk,hu,he⟩ := PrefixGram.coordinates T j m hj
    have ha := hq T j r hk hu
    rw [he]
    refine (remainder_size T j r hk _).trans (le_trans ?_ (Nat.le_add_left (w.eval (size T)) _))
    simp only [w, eval_mul, eval_add, eval_ofNat, eval_X]
    apply Nat.mul_le_mul_left
    omega
  · rw [untouched T m j (by omega), rationalVector_eq_sum]
    refine (sum_le _ hn (b := 2) (fun _ ↦ by change EncodingSize.rational 0 ≤ 2; decide)).trans ?_
    rw [Nat.mul_comm]
    exact Nat.le_add_right _ _

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (T : Table n) (m : ℕ),
    WordOrthogonalTable.cost T m + size (table T m) ≤ p.eval (size T) := by
  obtain ⟨q,hq⟩ := prefix_size
  obtain ⟨p,hp⟩ := ScanUniform.uniform
  refine ⟨X * p.comp (X + q) + q, ?_⟩
  intro n T m
  rw [eval_add, eval_mul, eval_X, eval_comp, eval_add, eval_X]
  refine Nat.add_le_add ?_ (hq T m)
  let u := p.eval (size T + q.eval (size T))
  suffices WordOrthogonalTable.cost T m ≤ min m n * u from
    this.trans (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (dimension T)))
  induction m with
  | zero => simp [WordOrthogonalTable.cost]
  | succ m ih =>
    rw [WordOrthogonalTable.cost]
    split
    · rename_i h
      have he := (hp (T ⟨m,h⟩) (table T m) ⟨m,h⟩).trans
        (evalMono p (Nat.add_le_add (entry T _) (hq T m)))
      rw [min_eq_left h, Nat.succ_mul]
      rw [min_eq_left h.le] at ih
      exact Nat.add_le_add ih ((Nat.le_add_right _ _).trans he)
    · exact ih.trans (Nat.mul_le_mul_right _ (by omega))

end FlatnessBits.TableUniform
