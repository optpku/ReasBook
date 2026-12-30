/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairLcm

/-! Clearing the denominators of a single row. The size estimate includes
the empty tail, whose common denominator is one. Each scaled entry is
obtained by evaluating a rational product and reducing it on words. -/
namespace FlatnessBits.RowScale
open Polynomial FractionExpr
open EncodingSize (rationalVector)
variable {n : ℕ}

theorem cons (r : Fin (n + 1) → ℚ) :
    rational_vector_common_denominator r =
      Nat.lcm (r 0).den (rational_vector_common_denominator (Fin.tail r)) := by
  unfold rational_vector_common_denominator
  rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.map_eq_image, Finset.lcm_insert,
    Finset.lcm_image]
  rfl

theorem split (r : Fin (n + 1) → ℚ) :
    rationalVector r = EncodingSize.rational (r 0) + rationalVector (Fin.tail r) := by
  rw [rationalVector, Fin.sum_univ_succ]
  rfl

theorem bounds (r : Fin n → ℚ) :
    let d := rational_vector_common_denominator r
    d ≠ 0 ∧ d.size ≤ rationalVector r + 1 ∧ n ≤ rationalVector r := by
  induction n with
  | zero => simp [rational_vector_common_denominator, rationalVector]
  | succ n ih =>
    let a := (r 0).den
    let b := rational_vector_common_denominator (Fin.tail r)
    obtain ⟨hb, hs, hn⟩ := ih (Fin.tail r)
    have ha : 0 < a := (r 0).den_pos
    have hl := PairLcm.size a b
    rw [cons, split, EncodingSize.rational_eq]
    unfold a b at hl
    exact ⟨Nat.lcm_ne_zero ha.ne' hb, by omega, by omega⟩

def entry (d : ℕ) (x : ℚ) : Expr := .mul (.lit d) (.lit x)

def scale (d : ℕ) (r : Fin n → ℚ) : Option ((Fin n → ℤ) × ℕ) := do
  let (v, t) ← FractionValue.tabulate n fun i ↦ ReducedValue.eval (entry d (r i))
  return ((fun i ↦ (v i).num), t)

theorem weight_le (r : Fin n → ℚ) (i : Fin n) :
    weight (entry (rational_vector_common_denominator r) (r i)) ≤
      2 * rationalVector r + 9 := by
  have hd := (bounds r).2.1
  have hi : EncodingSize.rational (r i) ≤ rationalVector r :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (r k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simp only [entry, weight, EncodingSize.rational_eq, Rat.num_natCast, Int.natAbs_natCast,
    Rat.den_natCast, Nat.size_one] at hi ⊢
  omega

noncomputable def budget : Polynomial ℕ :=
  X * ReducedValue.limit.comp (2 * X + 9)

theorem execution (r : Fin n → ℚ) : ∃ t,
    scale (rational_vector_common_denominator r) r =
      some (common_denominator_scaled_vector r, t) ∧ t ≤ budget.eval (rationalVector r) := by
  let d := rational_vector_common_denominator r
  let e := fun i ↦ entry d (r i)
  refine ⟨∑ i, ReducedValue.cost (e i), ?_, ?_⟩
  · rw [scale, FractionValue.tabulate_spec n _ (fun i ↦ val (e i))
      (fun i ↦ ReducedValue.cost (e i)) (fun i ↦ ReducedValue.execution (e i))]
    rfl
  · simp only [budget, eval_mul, eval_X, eval_comp, eval_add, eval_ofNat]
    calc
      _ ≤ ∑ _i : Fin n, ReducedValue.limit.eval (2 * rationalVector r + 9) :=
        Finset.sum_le_sum fun i _ ↦ (ReducedValue.bound (e i)).trans (evalMono _ (weight_le r i))
      _ ≤ _ := by
        simpa using Nat.mul_le_mul_right
          (ReducedValue.limit.eval (2 * rationalVector r + 9)) (bounds r).2.2

end FlatnessBits.RowScale
