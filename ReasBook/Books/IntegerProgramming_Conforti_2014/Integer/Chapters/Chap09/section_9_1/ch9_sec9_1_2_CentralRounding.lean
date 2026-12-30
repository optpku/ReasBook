/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralInput

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Exact rational reference procedure. The bound below counts queries,
not binary operations or the sizes of the intermediate rational matrices. -/
def inputBits := precision n m (rational_linear_system_encoding_size A b)
def rounding := run A b (inputBits A b)

theorem correct (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    FrameRounding.Valid A b (rounding A b) := valid A b hi hc _ (enough A b)

open Polynomial EncodingSize

noncomputable def queryPolynomial : Polynomial ℕ :=
  let k := X * (X + 1)
  let d := (X + (X * k + X)) * X + 1
  let e := X * (2 * d + 1)
  let l := 32 * (1 + (X + X) + e) + X * X + 2
  512 * (k + 1) * ((k + (l + 2) + k + (15 + l * 11)) * k + 1)

theorem eval_count (s : ℕ) : queryPolynomial.eval s = count s (precision s s s) := by
  simp only [queryPolynomial,eval_mul,eval_add,eval_one,eval_X,eval_ofNat,
    count,precision,ceilingBits,detBits,dim,rounds,block,radiusBits]

theorem uniform_queries (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (queries A b (inputBits A b)).length ≤
      queryPolynomial.eval (rational_linear_system_encoding_size A b) := by
  let s := rational_linear_system_encoding_size A b
  have hn : n ≤ s := DirectionCharge.dimension A b hc
  have hm : m ≤ s := (vector_size_ge b).trans (Nat.le_add_left _ _)
  rw [query_count,eval_count]
  have hk : dim n ≤ dim s := by unfold dim; gcongr
  have he : inputBits A b ≤ precision s s s := by
    change precision n m s ≤ _
    unfold precision ceilingBits detBits
    gcongr
  change count n (inputBits A b) ≤ count s (precision s s s)
  unfold count rounds radiusBits block
  gcongr

end FlatnessBits.Central
