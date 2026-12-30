/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Shift
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Signed

/-! Dyadic factors from a single loaded word and repeated machine doubling.
The count includes the load and shifts, excluding input padding, iteration
control, decoding and normalization of the final pair. -/
namespace FlatnessBits.DyadicWord
open Binary FractionOps Polynomial

private def shifts : ℕ → Bits → Option (Bits × ℕ)
  | 0, x => some (x,0)
  | k + 1, x => do
    let (y,t) ← shifts k x
    let (z,u) ← double y
    return (z,t+u)

private theorem shifts_spec (k w : ℕ) :
    shifts k (word w 1) = some (word w ((2 : ℤ)^k),k * doubleCost w) := by
  induction k with
  | zero => simp [shifts]
  | succ k ih => simp [shifts,ih,double_word,pow_succ',Nat.succ_mul]

def run (k : ℕ) : Option ((ℚ × ℚ) × ℕ) := do
  let (one,t) ← load (k + 2) 1
  let (x,u) ← shifts k one
  let a := decode x
  let b := decode one
  return ((Rat.divInt a b, Rat.divInt b a), t+u)

def cost (k : ℕ) := loadCost (k + 2) 1 + k * doubleCost (k + 2)

theorem execution (k : ℕ) : run k = some (((2 : ℚ)^k, ((2 : ℚ)^k)⁻¹), cost k) := by
  have h1 : (1 : ℤ).natAbs.size ≤ k + 2 := by rw [show (1 : ℤ).natAbs.size = 1 by rfl]; omega
  have hone : EncodingSize.integer 1 ≤ k + 2 := by
    rw [show EncodingSize.integer 1 = 2 by rfl]
    omega
  have hx : EncodingSize.integer ((2 : ℤ)^k) ≤ k + 2 := by
    rw [EncodingSize.integer_eq,Int.natAbs_pow,show (2 : ℤ).natAbs = 2 by rfl,Nat.size_pow]
  simp [run,load_spec _ _ h1,shifts_spec,decode_word _ _ hx,decode_word _ _ hone,
    Rat.divInt_eq_div,cost]

theorem exact_cost (k : ℕ) : cost k = 2*k^2 + 8*k + 9 := by
  simp only [cost,loadCost,doubleCost,show (1 : ℤ).natAbs.size = 1 by rfl]
  ring

theorem polynomial : ∃ p : Polynomial ℕ, ∀ k, cost k ≤ p.eval k := by
  refine ⟨2*X^2 + 8*X + 9, fun k ↦ ?_⟩
  simp [exact_cost]

end FlatnessBits.DyadicWord
