/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShapeInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedQuotient

/-! Adapt the column solves of WordVertex and WordShapeInverse to also
count rational normalization after determinant evaluations and division.
Column tabulation, transposition and host control are outside the subtotal. -/

namespace FlatnessBits.ReducedVertex
open FractionExpr DetRows Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m)

def run : Option ((Fin n → ℚ) × ℕ) := do
  let (d,t) ← ReducedValue.eval (denom A r)
  let (x,u) ← FractionValue.tabulate n (fun j ↦ do
    let (c,v) ← ReducedValue.eval (coord A b r j)
    let (q,w) ← ReducedQuotient.run c d
    return (q,v+w))
  return (x,t+u)

def ticks (e : Expr) := ReducedValue.cost e

def cost := ticks (denom A r) + ∑ j, (ticks (coord A b r j) +
  ReducedQuotient.cost (val (coord A b r j)) (val (denom A r)))

theorem execution (hu : IsUnit (A.submatrix r id).det) :
    run A b r = some (VertexTest.candidate A b r, cost A b r) := by
  let f (j : Fin n) : Option (ℚ × ℕ) := do
    let (c,v) ← ReducedValue.eval (coord A b r j)
    let (q,w) ← ReducedQuotient.run c (val (denom A r))
    return (q,v+w)
  let t (j : Fin n) := ticks (coord A b r j) +
    ReducedQuotient.cost (val (coord A b r j)) (val (denom A r))
  have hf (j : Fin n) : f j = some (VertexTest.candidate A b r j, t j) := by
    simp only [f, t, ReducedValue.execution, Option.bind_eq_bind, Option.bind_some,
      ReducedQuotient.execution, coord_val A b r hu, denom_val, mul_div_cancel_right₀ _ hu.ne_zero]
    all_goals rfl
  have ht := FractionValue.tabulate_spec n f (VertexTest.candidate A b r) t hf
  unfold f at ht
  simp only [run, ReducedValue.execution (denom A r), Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind] at ht
  rw [ht]
  rfl

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m),
    cost A b r ≤ p.eval (n + rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := DetExpr.entry_bound n
  obtain ⟨q,hq⟩ := ReducedQuotient.polynomial
  let t := ReducedValue.limit.comp p
  refine ⟨t + C n * (t + q.comp (2 * p)), ?_⟩
  intro m A b r
  let s := n + rational_linear_system_encoding_size A b
  have hA (i : Fin m) (j : Fin n) : EncodingSize.rational (A i j) ≤ s := by
    have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have he : EncodingSize.rational (A i j) ≤ EncodingSize.rationalVector (A i) :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (A i k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    unfold s rational_linear_system_encoding_size
    omega
  have hb (i : Fin m) : EncodingSize.rational (b i) ≤ s := by
    have he : EncodingSize.rational (b i) ≤ EncodingSize.rationalVector b :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (b k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    unfold s rational_linear_system_encoding_size
    omega
  have hd : weight (denom A r) ≤ p.eval s := hp _ _ fun i j ↦ hA (r i) j
  have hc (j : Fin n) : weight (coord A b r j) ≤ p.eval s := by
    apply hp
    intro i k
    by_cases h : k = j
    · subst k
      rw [Matrix.updateCol_self]
      exact hb (r i)
    · rw [Matrix.updateCol_ne h]
      exact hA (r i) k
  simp only [cost, t, eval_add, eval_mul, eval_C, eval_ofNat, eval_comp]
  refine Nat.add_le_add ((ReducedValue.bound _).trans (evalMono _ hd)) ?_
  rw [show n * _ = ∑ _ : Fin n, (ReducedValue.limit.eval (p.eval s) +
    q.eval (2 * p.eval s)) by simp [s]]
  refine Finset.sum_le_sum fun j _ ↦ Nat.add_le_add
    ((ReducedValue.bound _).trans (evalMono _ (hc j))) ?_
  exact hq _ _ _ ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 (hc j)))
    ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 hd))

end FlatnessBits.ReducedVertex

namespace FlatnessBits.ReducedInverse
open Polynomial EncodingSize
variable {n : ℕ} (B : Columns.Shape n)

private def unitVec (j : Fin n) : Fin n → ℚ := Pi.single j 1

def run : Option (Columns.Shape n × ℕ) := do
  let (cols,t) ← FractionValue.tabulate n (fun j ↦ ReducedVertex.run B (unitVec j) id)
  return (Matrix.of (fun i j ↦ cols j i),t)

def cost := ∑ j, ReducedVertex.cost B (unitVec j) id

theorem execution (h : IsUnit B.det) :
    run B = some (Checked.shapeInverse B, cost B) := by
  have hc (j : Fin n) : ReducedVertex.run B (unitVec j) id =
      some ((Checked.shapeInverse B).col j, ReducedVertex.cost B (unitVec j) id) := by
    rw [ReducedVertex.execution _ _ _ (by simpa using h)]
    simp only [VertexTest.candidate,unitVec,Matrix.submatrix_id_id,Function.comp_id,
      Matrix.mulVec_single_one]
  rw [run, FractionValue.tabulate_spec _ _ _ _ hc]
  rfl

private theorem rhs_size (j : Fin n) : rationalVector (unitVec j) ≤ n * 3 := by
  have he (i : Fin n) : EncodingSize.rational (unitVec j i) ≤ 3 := by
    by_cases hi : i = j
    · rw [unitVec,hi,Pi.single_eq_same]
      decide
    · rw [unitVec,Pi.single_eq_of_ne hi]
      decide
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, rationalVector]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : Columns.Shape d), IsUnit B.det →
    cost B + rational_matrix_encoding_size (Checked.shapeInverse B) ≤
      p.eval (rational_matrix_encoding_size B) := by
  obtain ⟨p, hp⟩ := ReducedVertex.polynomial d
  obtain ⟨q, hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨C d * p.comp (C d + (X + C (d * 3))) + q, ?_⟩
  intro B h
  simp only [eval_add,eval_mul,eval_C,eval_comp,eval_X,Checked.inverse_q B h]
  refine Nat.add_le_add ?_ (hq d B h)
  let s := d + (rational_matrix_encoding_size B + d * 3)
  have hc (j : Fin d) : ReducedVertex.cost B (unitVec j) id ≤ p.eval s :=
    (hp B (unitVec j) id).trans (evalMono p (Nat.add_le_add_left
      (Nat.add_le_add_left (rhs_size j) _) _))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, cost, s]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hc i

end FlatnessBits.ReducedInverse
