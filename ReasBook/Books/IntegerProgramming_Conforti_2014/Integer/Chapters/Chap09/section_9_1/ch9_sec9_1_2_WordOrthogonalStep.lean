/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexLength
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! One rational vector update for a supplied scalar. Each coordinate
executes word arithmetic and fraction reduction. The arithmetic subtotal
excludes host indexing, expression assembly and final decoding. -/
namespace FlatnessBits.WordOrthogonalStep
open FractionExpr EncodingSize Polynomial
variable {n : ℕ} (x y : Fin n → ℚ) (q : ℚ)

def entry (i : Fin n) : Expr := .sub (.lit (x i)) (.mul (.lit q) (.lit (y i)))

def run : Option ((Fin n → ℚ) × ℕ) :=
  FractionValue.tabulate n fun i ↦ ReducedValue.eval (entry x y q i)

def cost : ℕ := ∑ i, ReducedValue.cost (entry x y q i)

theorem execution : run x y q = some (x - q • y, cost x y q) :=
  FractionValue.tabulate_spec n _ (x - q • y) (fun i ↦ ReducedValue.cost (entry x y q i))
    (fun i ↦ ReducedValue.execution (entry x y q i))

theorem entry_weight (i : Fin n) :
    weight (entry x y q i) = EncodingSize.rational (x i) + EncodingSize.rational (y i) + (EncodingSize.rational q + 10) := by
  simp only [entry, weight]
  omega

theorem output_bound :
    rationalVector (x - q • y) ≤
      2 * (rationalVector x + rationalVector y + n * (EncodingSize.rational q + 10)) := by
  calc
    _ ≤ ∑ i, 2 * weight (entry x y q i) :=
      Finset.sum_le_sum fun i _ ↦ VertexLength.reduced_size (entry x y q i)
    _ = _ := by
      simp only [← Finset.mul_sum, entry_weight, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, rationalVector_eq_sum]
      rw [Nat.mul_add n]

def size := rationalVector x + rationalVector y + EncodingSize.rational q

theorem weight_le (i : Fin n) : weight (entry x y q i) ≤ size x y q + 10 := by
  have h (v : Fin n → ℚ) : EncodingSize.rational (v i) ≤ rationalVector v :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (v j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  rw [entry_weight, size, ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (h x) (h y)) _) _

noncomputable def envelope : Polynomial ℕ :=
  X * (ReducedValue.limit.comp (X + 10) + 2 * (X + 10))

theorem bound :
    cost x y q + rationalVector (x - q • y) ≤ envelope.eval (size x y q) := by
  let s := size x y q
  have hn : n ≤ s := (vector_size_ge x).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have he (i : Fin n) : ReducedValue.cost (entry x y q i) + EncodingSize.rational ((x - q • y) i) ≤
      ReducedValue.limit.eval (s+10) + 2 * (s+10) := by
    have hw := weight_le x y q i
    exact Nat.add_le_add ((ReducedValue.bound _).trans (evalMono _ hw))
      ((VertexLength.reduced_size (entry x y q i)).trans (Nat.mul_le_mul_left 2 hw))
  rw [cost, rationalVector_eq_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, envelope,
    eval_mul, eval_add, eval_comp, eval_X, eval_ofNat]
  exact Nat.mul_le_mul_right _ hn

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x y : Fin n → ℚ) (q : ℚ),
    ∃ t, run x y q = some (x - q • y, t) ∧ t + rationalVector (x - q • y) ≤
      p.eval (rationalVector x + rationalVector y + EncodingSize.rational q) :=
  ⟨envelope, fun {_} x y q ↦ ⟨cost x y q, execution x y q, bound x y q⟩⟩

end FlatnessBits.WordOrthogonalStep
