/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost
import Mathlib.Data.Finset.Max

/-! Select the tightest upper or lower endpoint. Each comparison runs
the signed subtraction test and retains the measured instruction count. -/
namespace FlatnessBits.WordExtreme
open FractionExpr FractionEval

private def select (upper : Bool) : ℚ → List ℚ → Option (ℚ × ℕ)
  | x, [] => some (x, 0)
  | x, y :: ys => do
    let (z, t) ← select upper y ys
    let (ge, u) ← test (.sub (.lit x) (.lit z))
    return ((if ge == upper then z else x), t + u)

def run (upper : Bool) : List ℚ → Option (ℚ × ℕ)
  | [] => some (0, 0)
  | x :: xs => select upper x xs

private theorem ne (x : ℚ) (xs : List ℚ) : (x :: xs).toFinset.Nonempty :=
  ⟨x, by simp⟩

private def winner (upper : Bool) (x : ℚ) (xs : List ℚ) :=
  if upper then (x :: xs).toFinset.min' (ne x xs) else (x :: xs).toFinset.max' (ne x xs)

private theorem member (upper : Bool) (x : ℚ) (xs : List ℚ) :
    winner upper x xs ∈ x :: xs := by
  rw [← List.mem_toFinset, winner]
  split
  · exact Finset.min'_mem _ _
  · exact Finset.max'_mem _ _

private theorem combine (upper : Bool) (x y : ℚ) (ys : List ℚ) :
    (if decide (0 ≤ x - winner upper y ys) == upper then winner upper y ys else x) =
      winner upper x (y :: ys) := by
  have hn := ne y ys
  have eq : (x :: y :: ys).toFinset = insert x (y :: ys).toFinset := List.toFinset_cons
  have hmax (z : ℚ) : (if decide (0 ≤ x-z) == false then z else x) = max x z := by
    by_cases h : z ≤ x
    · simp [sub_nonneg, h]
    · simp [sub_nonneg, h, max_eq_right (le_of_not_ge h)]
  have hmin (z : ℚ) : (if decide (0 ≤ x-z) == true then z else x) = min x z := by
    by_cases h : z ≤ x
    · simp [sub_nonneg, h]
    · simp [sub_nonneg, h, min_eq_left (le_of_not_ge h)]
  cases upper
  · simp only [winner, Bool.false_eq_true, ↓reduceIte, eq, Finset.max'_insert _ _ hn, hmax]
  · simp only [winner, ↓reduceIte, eq, Finset.min'_insert _ _ hn, hmin]

private theorem spec (upper : Bool) (x : ℚ) (xs : List ℚ) :
    ∃ t, select upper x xs = some (winner upper x xs, t) ∧
      ∀ k, (∀ q ∈ x :: xs, EncodingSize.rational q ≤ k) →
        t ≤ xs.length * FractionCost.limit (2 * k + 6) := by
  induction xs generalizing x with
  | nil => exact ⟨0, by simp [select, winner], by simp⟩
  | cons y ys ih =>
    obtain ⟨t, ht, hb⟩ := ih y
    let e := Expr.sub (.lit x) (.lit (winner upper y ys))
    refine ⟨t + steps e, ?_, ?_⟩
    · rw [select, ht]
      simp only [Option.bind_eq_bind, Option.bind, Option.pure_def, test_spec, val, e]
      exact congrArg (fun z ↦ some (z, t + steps e)) (combine upper x y ys)
    · intro k h
      have hx := h x (by simp)
      have hz := h _ (List.mem_cons_of_mem _ (member upper y ys))
      have hw : weight e ≤ 2 * k + 6 := by
        simp only [e, weight]
        omega
      rw [List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add (hb k (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))
        ((FractionCost.bound e).trans (FractionCost.mono hw))

private theorem success (upper : Bool) (xs : List ℚ) : (run upper xs).isSome := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨_, ht, _⟩ := spec upper x xs
    rw [run, ht]
    rfl

/-- Read the cost from the successful program receipt. -/
def cost (upper : Bool) (xs : List ℚ) : ℕ := ((run upper xs).get (success upper xs)).2

private theorem cost_eq (upper : Bool) (xs : List ℚ) (v : ℚ) (t : ℕ)
    (h : run upper xs = some (v, t)) : cost upper xs = t := by
  simp [cost, h]

theorem execution (upper : Bool) (xs : List ℚ) :
    run upper xs = some ((if h : xs.toFinset.Nonempty then
      if upper then xs.toFinset.min' h else xs.toFinset.max' h else 0), cost upper xs) := by
  cases xs with
  | nil => simp [run, cost]
  | cons x xs =>
    obtain ⟨t, ht, _⟩ := spec upper x xs
    rw [dif_pos (ne x xs), cost_eq upper (x :: xs) _ t ht]
    exact ht

theorem bound (upper : Bool) (xs : List ℚ) (k : ℕ)
    (h : ∀ q ∈ xs, EncodingSize.rational q ≤ k) :
    cost upper xs ≤ xs.length * FractionCost.limit (2 * k + 6) := by
  cases xs with
  | nil => simp [cost, run]
  | cons x xs =>
    obtain ⟨t, ht, hb⟩ := spec upper x xs
    rw [cost_eq upper (x :: xs) _ t ht, List.length_cons]
    exact (hb k h).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end FlatnessBits.WordExtreme
