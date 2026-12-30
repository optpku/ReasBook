/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowScale

/-! Fold over all row denominators and use the resulting integer to
produce the actual vector fed to the projection and divisibility checks.
The subtotal follows every executed pair reduction and scaled entry. -/
namespace FlatnessBits.ClearRow
open Polynomial
open EncodingSize (rationalVector)
variable {n : ℕ}

def denominator : {n : ℕ} → (Fin n → ℚ) → Option (ℕ × ℕ)
  | 0, _ => some (1, 0)
  | _ + 1, r => do
    let (d, t) ← denominator (Fin.tail r)
    let (e, u) ← PairLcm.run (r 0).den d
    return (e, t + u)

theorem fold (r : Fin n → ℚ) : ∃ t,
    denominator r = some (rational_vector_common_denominator r, t) ∧
    t ≤ n * PairLcm.limit.eval (rationalVector r + 1) := by
  induction n with
  | zero =>
    exact ⟨0, by simp [denominator, rational_vector_common_denominator], Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t, ht, hb⟩ := ih (Fin.tail r)
    let d := rational_vector_common_denominator (Fin.tail r)
    obtain ⟨hd, hs, _⟩ := RowScale.bounds (Fin.tail r)
    refine ⟨t + PairLcm.cost (r 0).den d, ?_, ?_⟩
    · rw [denominator, ht, RowScale.cons]
      simp only [Option.bind_eq_bind, Option.bind_some, PairLcm.execution _ _ hd,
        Option.pure_def, d]
    · rw [Nat.succ_mul, RowScale.split, EncodingSize.rational_eq]
      refine Nat.add_le_add (hb.trans (Nat.mul_le_mul_left _ (evalMono _ (by omega))))
        ((PairLcm.bound _ _).trans (evalMono _ ?_))
      unfold d
      omega

def run (r : Fin n → ℚ) : Option ((Fin n → ℤ) × ℕ) := do
  let (d, t) ← denominator r
  let (v, u) ← RowScale.scale d r
  return (v, t + u)

noncomputable def budget : Polynomial ℕ :=
  X * PairLcm.limit.comp (X + 1) + RowScale.budget

theorem execution (r : Fin n → ℚ) :
    ∃ t, run r = some (common_denominator_scaled_vector r, t) ∧
      t ≤ budget.eval (rationalVector r) := by
  obtain ⟨t, ht, hb⟩ := fold r
  obtain ⟨u, hu, bu⟩ := RowScale.execution r
  refine ⟨t + u, ?_, ?_⟩
  · simp only [run, ht, Option.bind_eq_bind, Option.bind_some, hu, Option.pure_def]
  · rw [budget, eval_add, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    exact Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ (RowScale.bounds r).2.2)) bu

end FlatnessBits.ClearRow
