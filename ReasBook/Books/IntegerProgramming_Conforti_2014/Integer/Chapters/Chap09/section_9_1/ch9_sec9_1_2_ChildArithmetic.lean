/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowScale

/-! Form the rectangular system of (9.9) for any supplied integer
substitution. Each coefficient and each right-hand side is reduced on
words before serialization. Includes the last step to zero columns. -/
namespace FlatnessBits.ChildArithmetic
open BranchSearch FractionExpr FractionRows Polynomial
open scoped Matrix
variable {m n : ℕ} (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
  (b : Fin m → ℚ) (j : ℤ)

def entry (i : Fin m) (k : Fin n) :=
  dot (A i) (WordPoint.input (fun h ↦ c.D h k))

def rhs := slack A b (WordPoint.input (c.origin j))

theorem entry_val (i : Fin m) (k : Fin n) : val (entry c A i k) = c.childA A i k := by
  rw [entry, dot_val]
  rfl

theorem rhs_val (i : Fin m) : val (rhs c A b j i) = c.childb A b j i := by
  rw [rhs, slack_val]
  rfl

def cost := (∑ i, ∑ k, ReducedValue.cost (entry c A i k)) +
  ∑ i, ReducedValue.cost (rhs c A b j i)

def fromOrigin (z : Fin (n + 1) → ℤ) : Option ((Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let (M, t) ← FractionValue.tabulate m fun i ↦
    FractionValue.tabulate n fun k ↦ ReducedValue.eval (entry c A i k)
  let (v, u) ← FractionValue.tabulate m fun i ↦ ReducedValue.eval (slack A b (WordPoint.input z) i)
  return ((Matrix.of M, v), t + u)

def run := fromOrigin c A b (c.origin j)

theorem execution :
    run c A b j = some ((c.childA A, c.childb A b j), cost c A b j) := by
  have hr (i : Fin m) := FractionValue.tabulate_spec n
    (fun k ↦ ReducedValue.eval (entry c A i k)) (c.childA A i)
    (fun k ↦ ReducedValue.cost (entry c A i k))
    (fun k ↦ by simp only [ReducedValue.execution, entry_val])
  have hs := FractionValue.tabulate_spec m
    (fun i ↦ ReducedValue.eval (rhs c A b j i)) (c.childb A b j)
    (fun i ↦ ReducedValue.cost (rhs c A b j i))
    (fun i ↦ by simp only [ReducedValue.execution, rhs_val])
  unfold rhs at hs
  rw [run, fromOrigin, FractionValue.tabulate_spec m _ (c.childA A)
    (fun i ↦ ∑ k, ReducedValue.cost (entry c A i k)) hr]
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rfl

noncomputable def budget : Polynomial ℕ :=
  let p := ReducedValue.limit.comp (10 * X + 8)
  X * (X * p) + X * p

private theorem sum_le {k s t : ℕ} {f : Fin k → ℕ} (hk : k ≤ s) (h : ∀ i, f i ≤ t) :
    ∑ i, f i ≤ s * t := by
  calc
    _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ ↦ h i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right t hk

theorem bound : cost c A b j ≤ budget.eval (ReducedSize.inputSize A b c.D (c.origin j)) := by
  let s := ReducedSize.inputSize A b c.D (c.origin j)
  have hn := RestoreSize.dimension_le (c.origin j)
  have hm := (RowScale.bounds b).2.2
  have hm' : m ≤ s := by
    unfold s ReducedSize.inputSize rational_linear_system_encoding_size
    omega
  have hn' : n ≤ s := by unfold s ReducedSize.inputSize; omega
  have he (i k) : weight (entry c A i k) ≤ 10 * s + 8 := by
    have ha : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun h ↦ EncodingSize.rationalVector (A h))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hd := (WordPoint.cast_size (fun h ↦ c.D h k)).trans
      (Nat.mul_le_mul_left 2 (ReducedSize.column_size c.D k))
    rw [entry, dot_weight]
    unfold s ReducedSize.inputSize rational_linear_system_encoding_size
    omega
  have hr (i) : weight (rhs c A b j i) ≤ 10 * s + 8 := by
    apply (slack_weight _ _ _ _).trans
    have := WordPoint.cast_size (c.origin j)
    unfold s ReducedSize.inputSize
    omega
  simp only [budget, eval_mul, eval_add, eval_X, eval_comp, eval_ofNat]
  refine Nat.add_le_add (sum_le hm' fun i ↦ sum_le hn' fun k ↦ ?_) (sum_le hm' fun i ↦ ?_)
  · exact (ReducedValue.bound _).trans (evalMono _ (he i k))
  · exact (ReducedValue.bound _).trans (evalMono _ (hr i))

end FlatnessBits.ChildArithmetic
