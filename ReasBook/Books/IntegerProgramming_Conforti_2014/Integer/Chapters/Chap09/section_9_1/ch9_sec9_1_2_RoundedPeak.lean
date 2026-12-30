/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedLength

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

noncomputable def widthPoly : Polynomial ℕ :=
  let k := X * (X + 1)
  let d := (X + (X * k + X)) * X + 1
  let e := X * (2 * d + 1)
  let l := 32 * (1 + (X + X) + e) + X * X + 2
  let b := 15 + l * 11
  let p := b + 15 + 3 * k + (k * k + k + k)
  (k + (l + 2) + queryPolynomial * (k + 4)) + 2 * p + 3

theorem width_eval (s : ℕ) : widthPoly.eval s = pointWidth s (precision s s s) := by
  simp only [widthPoly,eval_mul,eval_add,eval_one,eval_X,eval_ofNat,eval_count,
    pointWidth,width,places,radiusBits,precision,ceilingBits,detBits,dim]

theorem width_mono {n l N L : ℕ} (hn : n ≤ N) (hl : l ≤ L) :
    pointWidth n l ≤ pointWidth N L := by
  have hk : dim n ≤ dim N := by unfold dim; gcongr
  unfold pointWidth width count places rounds radiusBits block
  gcongr

theorem width_uniform (hc : IsCompact (rational_matrix_polyhedron A b)) :
    pointWidth n (inputBits A b) ≤ widthPoly.eval (rational_linear_system_encoding_size A b) := by
  let s := rational_linear_system_encoding_size A b
  have hn : n ≤ s := DirectionCharge.dimension A b hc
  have hm : m ≤ s := (vector_size_ge b).trans (Nat.le_add_left _ _)
  rw [width_eval]
  apply width_mono hn
  change precision n m s ≤ precision s s s
  unfold precision ceilingBits detBits dim
  gcongr

noncomputable def peakPoly : Polynomial ℕ := X + (X * (X * widthPoly) + X * widthPoly)

theorem one_packet {z : Space n ℚ} {w : ℕ} (hw : 2 ≤ w)
    (h : ∀ i, EncodingSize.rational (z i) ≤ w) :
    AxisInner.size A b (mat z) (vec z) ≤
      rational_linear_system_encoding_size A b + (n * (n * w) + n * w) := by
  apply Nat.add_le_add_left
  apply Nat.add_le_add _ (Precision.vector_bound _ (fun i => h (i,none)))
  apply Precision.matrix_bound
  intro i j
  simp only [mat,Matrix.of_apply]
  split
  · rwa [show EncodingSize.rational 0 = 2 by decide]
  · exact h _

theorem peak_uniform (hc : IsCompact (rational_matrix_polyhedron A b)) :
    peak A b (points A b (inputBits A b)) ≤
      peakPoly.eval (rational_linear_system_encoding_size A b) := by
  have hw := width_uniform A b hc
  have hn := DirectionCharge.dimension A b hc
  have ht : 2 ≤ pointWidth n (inputBits A b) := by unfold pointWidth width; omega
  simp only [peakPoly,eval_mul,eval_add,eval_X]
  suffices ∀ zs, (∀ z ∈ zs, z ∈ points A b (inputBits A b)) →
      peak A b zs ≤ _ from this _ (fun _ h => h)
  intro zs
  induction zs with
  | nil => exact fun _ => Nat.zero_le _
  | cons z zs ih =>
    intro hz
    rw [peak]
    apply max_le _ (ih (fun y hy => hz _ (List.mem_cons_of_mem _ hy)))
    apply (one_packet A b ht (point_length A b _ z (hz z List.mem_cons_self))).trans
    gcongr

end FlatnessBits.Rounded
