/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordVertices
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexBudget
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexMean

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PeakSize

/-! The initial exponent uses the largest vertex length and a bound on
the logarithm of the number of vertices. Its polynomial is uniform even
though vertex enumeration itself is budgeted only for fixed dimensions. -/
namespace FlatnessBits.InitialCenter
open Polynomial VertexBudget VertexMean EncodingSize FractionExpr FractionRows
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def base (xs : List (Fin n → ℚ)) :=
  32 * (1 + size A b + PeakSize.peak xs)

def width (xs : List (Fin n → ℚ)) := base A b xs + m*n

def exponent := width A b (VertexList.points A b)

def run : Option (((Fin n → ℚ) × ℕ) × ℕ) := do
  let (xs,t) ← WordVertices.run A b
  let (a,u) ← WordMean.run xs
  return ((a,width A b xs),t+u)

def cost := WordVertices.cost A b + WordMean.cost (VertexList.points A b)

theorem execution : run A b = some ((center A b,exponent A b),cost A b) := by
  simp [run,WordVertices.execution,WordMean.execution,center,exponent,cost]

theorem slack_bound (x : Fin n → ℚ) (hx : x ∈ VertexList.points A b) (i : Fin m) :
    EncodingSize.rational (b i - (A *ᵥ x) i) ≤ base A b (VertexList.points A b) := by
  change EncodingSize.rational ((b - A *ᵥ x) i) ≤ _
  rw [← slack_val]
  apply (VertexLength.reduced_size _).trans
  have := slack_weight A b x i
  have := PeakSize.mem _ x hx
  unfold base size
  omega

theorem row_bound (i : Fin m) :
    EncodingSize.rational (A i ⬝ᵥ A i) ≤ exponent A b := by
  have h : rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun j ↦ rationalVector (A j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  apply (VertexLength.dot_size _ _).trans
  unfold exponent width base size rational_linear_system_encoding_size
  omega

theorem uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    exponent U v ≤ p.eval (size U v) := by
  obtain ⟨p,hp⟩ := PeakSize.polynomial
  refine ⟨32*(1 + X + p) + X*X,?_⟩
  intro r d U v
  have hr : r ≤ size U v := by
    have := vector_size_ge v
    unfold size rational_linear_system_encoding_size
    omega
  have hd : d ≤ size U v := Nat.le_add_right _ _
  simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat,exponent,width,base]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hp U v) _))
    (Nat.mul_le_mul hr hd)

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    cost U v + exponent U v + rationalVector (center U v) ≤ p.eval (size U v) := by
  obtain ⟨p,hp⟩ := WordVertices.polynomial d
  obtain ⟨q,hq⟩ := VertexBudget.mean_bound d
  obtain ⟨w,hw⟩ := uniform
  refine ⟨p + q + w,?_⟩
  intro r U v
  have hu : WordVertices.cost U v ≤ p.eval (size U v) := hp U v
  have hv := hq U v
  have he := hw U v
  dsimp only at hv
  simp only [eval_add,cost,center]
  omega

end FlatnessBits.InitialCenter
