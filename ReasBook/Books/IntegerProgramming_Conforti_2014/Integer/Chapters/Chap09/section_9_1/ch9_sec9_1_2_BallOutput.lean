/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InitialBalls
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DyadicWord
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSearch

/-! Encode two coarse rational balls using only copied diagonal entries,
avoiding rational products when forming the two scalar matrices. The
arithmetic subtotal includes generation of both powers by bit shifts. -/
namespace FlatnessBits.BallOutput
open InitialBalls InitialCenter VertexMean VertexBudget Polynomial
open Columns (Shape)
variable {m n : ℕ}

def diag (n : ℕ) (q : ℚ) : Shape n :=
  Matrix.of (fun i j ↦ if i = j then q else 0)

theorem diag_eq (n : ℕ) (q : ℚ) : diag n q = shape n q := by
  ext i j
  by_cases h : i = j <;> simp [h,diag,shape]

theorem shape_size (q : ℚ) (k : ℕ) (h : EncodingSize.rational q ≤ k) (hk : 2 ≤ k) :
    rational_matrix_encoding_size (shape n q) ≤ n * (n*k) := by
  rw [← diag_eq]
  have hr (i : Fin n) : EncodingSize.rationalVector (diag n q i) ≤ n*k := by
    calc
      _ ≤ ∑ _ : Fin n, k := by
        apply Finset.sum_le_sum
        intro j _
        simp only [diag,Matrix.of_apply]
        split
        · exact h
        · exact (show EncodingSize.rational 0 ≤ 2 by decide).trans hk
      _ = _ := by simp
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hr i)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

abbrev Output := Bits × Bits × ℕ

def construct : Option (Output × ℕ) := do
  let ((a,k),t) ← InitialCenter.run A b
  let ((p,_),u) ← DyadicWord.run (2*k)
  let ((_,q),v) ← DyadicWord.run k
  return ((system (diag n p) a,system (diag n q) a,k),t+u+v)

def out : Output :=
  (system (small A b) (center A b),system (large A b) (center A b),exponent A b)

def steps :=
  InitialCenter.cost A b + DyadicWord.cost (2*exponent A b) + DyadicWord.cost (exponent A b)

theorem execution : construct A b = some (out A b,steps A b) := by
  simp [construct,InitialCenter.execution,DyadicWord.execution,diag_eq,out,steps,small,large]

def length (o : Output) := o.1.length + o.2.1.length + o.2.2

theorem length_bound :
    length (out A b) ≤
      2 * (5 * (n * (n * (2*exponent A b+3)) + EncodingSize.rationalVector (center A b)) +
        2*n.size + 2) + exponent A b := by
  have hs : rational_matrix_encoding_size (small A b) ≤ n * (n * (2*exponent A b+3)) :=
    shape_size _ _ (DyadicSize.factor_size _).1 (by omega)
  have hl : rational_matrix_encoding_size (large A b) ≤ n * (n * (2*exponent A b+3)) :=
    shape_size _ _ ((DyadicSize.factor_size _).2.trans (by omega)) (by omega)
  have hi := (size_bounds (small A b) (center A b)).2
  have ho := (size_bounds (large A b) (center A b)).2
  unfold rational_linear_system_encoding_size at hi ho
  simp only [length,out]
  omega

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    steps U v + length (out U v) ≤ p.eval (size U v) := by
  obtain ⟨p,hp⟩ := InitialCenter.polynomial d
  obtain ⟨q,hq⟩ := DyadicWord.polynomial
  refine ⟨p + q.comp (2*p) + q.comp p +
    (2 * (5 * (C d * (C d * (2*p+3)) + p) + 2*C d.size + 2) + p),?_⟩
  intro r U v
  have h := hp U v
  have hk : exponent U v ≤ p.eval (size U v) := by omega
  have ha : EncodingSize.rationalVector (center U v) ≤ p.eval (size U v) := by omega
  simp only [eval_add,eval_mul,eval_C,eval_comp,eval_ofNat,steps]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by omega)
    ((hq _).trans (evalMono _ (Nat.mul_le_mul_left 2 hk))))
    ((hq _).trans (evalMono _ hk))) ((length_bound U v).trans ?_)
  gcongr

end FlatnessBits.BallOutput
