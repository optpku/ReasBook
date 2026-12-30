/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Columns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Specialize affine reconstruction to an integer matrix image. The
arithmetic counter measures the executed multiplication and addition
instructions. Host traversal, packing and unpacking remain separate. -/
open scoped Matrix
namespace FlatnessBits.IntegerImage
open Polynomial

variable {n : ℕ} (V : Columns.ZMatrix n) (z : Fin n → ℤ)

def run : Option ((Fin n → ℤ) × ℕ) := Binary.recover V 0 z

theorem width : RestoreSize.inputSize V 0 z =
    RestoreSize.matrixSize V + EncodingSize.integerVector z + n := by
  have hz : EncodingSize.integerVector (0 : Fin n → ℤ) = n := by
    simp [EncodingSize.integerVector_eq_sum]
  rw [RestoreSize.inputSize,hz]
  omega

theorem execution : run V z = some (V *ᵥ z,
    n^2 * Binary.termCost (RestoreSize.matrixSize V + EncodingSize.integerVector z + n)) := by
  rw [run,Binary.recover_spec,restore,zero_add,Binary.affineCost,width,← mul_assoc,sq]

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (V : Columns.ZMatrix n) (z : Fin n → ℤ),
    ∃ t, run V z = some (V *ᵥ z, t) ∧
      t ≤ p.eval (RestoreSize.matrixSize V + EncodingSize.integerVector z) := by
  refine ⟨X^2 * (8 * (2*X)^2 + 11 * (2*X) + 3), ?_⟩
  intro n V z
  refine ⟨_, execution V z, ?_⟩
  simp only [eval_mul,eval_pow,eval_add,eval_ofNat,eval_X,← Binary.termCost_eq]
  have hn : n ≤ RestoreSize.matrixSize V + EncodingSize.integerVector z :=
    (RestoreSize.dimension_le z).trans (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (Binary.termCost_mono (by omega))

end FlatnessBits.IntegerImage
