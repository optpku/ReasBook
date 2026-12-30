/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordQuotient

/-! Coordinatewise arithmetic mean. The step subtotal includes expression
evaluation and quotient arithmetic, excluding traversal, normalization and
tabulation. On an empty list the result is zero by rational division. -/

namespace FlatnessBits.WordMean
open EncodingSize FractionExpr Polynomial
variable {n : ℕ}

private def tree (i : Fin n) : List (Fin n → ℚ) → Expr
  | [] => .lit 0
  | x :: xs => .add (.lit (x i)) (tree i xs)

variable (xs : List (Fin n → ℚ))

def mean : Fin n → ℚ := fun i ↦ (xs.map (fun x ↦ x i)).sum / (xs.length : ℚ)

private theorem tree_val (i : Fin n) :
    val (tree i xs) = (xs.map fun x ↦ x i).sum := by
  induction xs <;> simp [tree, val, *]

private theorem tree_size (i : Fin n) :
    weight (tree i xs) ≤ 4 + 4 * xs.length + (xs.map rationalVector).sum := by
  induction xs with
  | nil => change weight (.lit 0) ≤ 4; decide
  | cons x xs ih =>
    have h : EncodingSize.rational (x i) ≤ rationalVector x :=
      Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (x j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [tree, weight, List.length_cons, List.map_cons, List.sum_cons]
    omega

private def coord (i : Fin n) : Option (ℚ × ℕ) := do
  let (q,t) ← FractionValue.eval (tree i xs)
  let (r,u) ← WordQuotient.run q xs.length
  return (r,t+u)

private def subtotal (i : Fin n) :=
  FractionEval.charge (weight (tree i xs)) (tree i xs) +
    WordQuotient.cost (val (tree i xs)) xs.length

def run : Option ((Fin n → ℚ) × ℕ) := FractionValue.tabulate n (coord xs)
def cost := ∑ i, subtotal xs i

theorem execution : run xs = some (mean xs,cost xs) := by
  apply FractionValue.tabulate_spec
  intro i
  simp [coord, FractionValue.execution, WordQuotient.execution, mean, subtotal, tree_val]

private theorem coord_bound (i : Fin n) (s : ℕ)
    (hs : n + xs.length + (xs.map rationalVector).sum ≤ s) :
    subtotal xs i + EncodingSize.rational (mean xs i) ≤
      FractionCost.limit (4*s+4) + FractionCost.limit (2*(8*s+8)+6) + (4*(8*s+8)+3) := by
  have hw : weight (tree i xs) ≤ 4*s+4 := by have := tree_size xs i; omega
  have hx : EncodingSize.rational (val (tree i xs)) ≤ 8*s+8 := by
    have := VertexLength.reduced_size (tree i xs)
    omega
  have hy : EncodingSize.rational (xs.length : ℚ) ≤ 8*s+8 := by
    have hm : xs.length.size ≤ xs.length := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [rational_eq, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
    omega
  rw [mean, ← tree_val]
  exact Nat.add_le_add
    (Nat.add_le_add ((FractionValue.bound _).trans (FractionCost.mono hw))
      (WordQuotient.cost_le _ _ _ hx hy))
    (WordQuotient.size _ _ _ hx hy)

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (xs : List (Fin n → ℚ)),
    cost xs + rationalVector (mean xs) ≤ p.eval (n + xs.length + (xs.map rationalVector).sum) := by
  refine ⟨X * (WordPolynomial.limit (4*X+4) + WordPolynomial.limit (2*(8*X+8)+6) +
    (4*(8*X+8)+3)), ?_⟩
  intro n xs
  let s := n + xs.length + (xs.map rationalVector).sum
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coord_bound xs i s le_rfl)
  rw [cost,rationalVector,← Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  simp only [eval_mul,eval_add,eval_X,WordPolynomial.limit_eval,eval_ofNat]
  exact hh.trans (Nat.mul_le_mul_right _ (show n ≤ s by unfold s; omega))

end FlatnessBits.WordMean
