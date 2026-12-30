/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireTask

namespace FlatnessBits.LayerWireFixed
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open FixedProjection (direction)

noncomputable def width (n : ℕ) := X + decisionPoly (n + 1) 0

theorem sized (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    size A b (direction A i) ≤ (width n).eval (rational_linear_system_encoding_size A b) := by
  rw [width,eval_add,eval_X,size]
  exact Nat.add_le_add le_rfl (FixedProjection.length A b i)

def generate (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (i : Fin m) := do
  let (d,t) ← ClearRow.run (A i)
  let (x,u) := PlainDirection.write ⟨m,n+1,A,b⟩ d
  return (x,t+u)

noncomputable def budget (n : ℕ) :=
  ClearRow.budget + (40 * decisionPoly (n+1) 0 + 8 * (5*X+C (2*(n+1).size+2)) + 13)

theorem generated (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    ∃ t, generate A b i = some (DirectionBits.input A b (direction A i),t) ∧
      t ≤ (budget n).eval (rational_linear_system_encoding_size A b) := by
  let s : SystemReader.Input := ⟨m,n+1,A,b⟩
  obtain ⟨t,ht,bt⟩ := ClearRow.execution (A i)
  change ClearRow.run (A i) = some (direction A i,t) at ht
  have hw := PlainDirection.written s (direction A i)
  refine ⟨t + (PlainDirection.write s (direction A i)).2,?_,?_⟩
  · have eq : PlainDirection.write s (direction A i) =
        (DirectionBits.input A b (direction A i),(PlainDirection.write s (direction A i)).2) :=
      Prod.ext hw.2.1 rfl
    rw [generate,ht]
    exact congrArg (fun z : Bits × ℕ => some (z.1,t+z.2)) eq
  · have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k => EncodingSize.rationalVector (A k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi : EncodingSize.rationalVector (A i) ≤ rational_linear_system_encoding_size A b :=
      hr.trans (Nat.le_add_right _ _)
    rw [budget,eval_add]
    refine Nat.add_le_add (bt.trans (evalMono _ hi)) (hw.2.2.2.2.trans ?_)
    change 20*(vector (direction A i)).length+8*(system A b).length+13 ≤ _
    rw [RestoreSize.vector_bits]
    simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
    have h := FixedProjection.length A b i
    have hs := (size_bounds A b).2
    omega

end FlatnessBits.LayerWireFixed
