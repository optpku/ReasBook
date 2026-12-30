/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost

/-! The expression for each entry produced by the textbook elimination step.
The last column is eliminated, and the right hand side uses the same operation.
The height bound applies also when no pairs survive. -/
namespace FlatnessBits.ProjectionEntry
open FractionExpr Projection

variable {m n : ℕ}

def entry (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) : Index m → Expr
  | .inl (i,k) => .sub (.mul (.lit (A i (Fin.last n))) (.lit (v k)))
      (.mul (.lit (A k (Fin.last n))) (.lit (v i)))
  | .inr i => .lit (v i)

theorem correct (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) (r : Index m) :
    val (entry A v r) = combine A v r := by
  rcases r with ⟨_,_⟩|_ <;> rfl

theorem width (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) (k : ℕ)
    (ha : ∀ i, EncodingSize.rational (A i (Fin.last n)) ≤ k)
    (hv : ∀ i, EncodingSize.rational (v i) ≤ k) (r : Index m) :
    weight (entry A v r) ≤ 4*k+14 := by
  rcases r with ⟨i,j⟩|i
  · simp only [entry,weight]
    have := ha i
    have := ha j
    have := hv i
    have := hv j
    omega
  · simp only [entry,weight]
    have := hv i
    omega

theorem next (s : Projection.System (n + 1)) (k : ℕ) (h : Fits s k) :
    Fits (step s.A s.b) (8*(k+1)+1) := by
  have small (q : ℚ) (hq : EncodingSize.rational q ≤ k) : ReducedSize.height q + 1 ≤ k+1 := by
    rw [EncodingSize.rational_eq] at hq
    unfold ReducedSize.height
    omega
  have hh := step_height s (k+1)
    ⟨fun i j ↦ small _ (h.1 i j), fun i ↦ small _ (h.2 i)⟩
  have big (q : ℚ) (hq : ReducedSize.height q + 1 ≤ 4*(k+1)) :
      EncodingSize.rational q ≤ 8*(k+1)+1 := by
    rw [EncodingSize.rational_eq]
    unfold ReducedSize.height at hq
    omega
  exact ⟨fun i j ↦ big _ (hh.1 i j),fun i ↦ big _ (hh.2 i)⟩

end FlatnessBits.ProjectionEntry
