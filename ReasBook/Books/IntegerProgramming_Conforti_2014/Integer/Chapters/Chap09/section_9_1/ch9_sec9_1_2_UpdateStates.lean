/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateHistory

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)
open BallSpace BallGain BallBox Columns FlatnessSupport Polynomial
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def depth := 15 + inputBits A b * 11
def digits := places (dim n) (depth A b)
def trajectory := states (depth A b) (normalAt A b) (count n (inputBits A b))
  (initial (Index n) (radiusBits n (inputBits A b)))

def before (S : State (Index n)) := Central.advance S (normalAt A b S.2)

theorem trajectory_centers :
    (trajectory A b).map Prod.snd = points A b (inputBits A b) := centers _ _ _ _

theorem trajectory_length (hc : IsCompact (rational_matrix_polyhedron A b)) :
    (trajectory A b).length ≤ queryPolynomial.eval (rational_linear_system_encoding_size A b) := by
  rw [← List.length_map (f := Prod.snd),trajectory_centers]
  exact point_count_uniform A b hc

theorem trajectory_size (hc : IsCompact (rational_matrix_polyhedron A b)) :
    let W := widthPoly.eval (rational_linear_system_encoding_size A b)
    dim n + digits A b ≤ W ∧ ∀ S ∈ trajectory A b, Fits S W := by
  intro W
  have hw := width_uniform A b hc
  constructor
  · apply le_trans _ hw
    unfold pointWidth Rounded.width digits depth radiusBits
    omega
  intro S hs
  have h := history_bound (depth A b) (normalAt A b) (count n (inputBits A b))
    (radiusBits n (inputBits A b)) _ (init_bound _) (init_fits _ _) _ hs
  rw [dimension] at h
  exact enlarge h hw

theorem before_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∀ S ∈ trajectory U v, tableSize (before U v S) ≤
      p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨f,hf⟩ := normal_uniform
  refine ⟨rawPoly.comp (widthPoly + f),?_⟩
  intro r d U v hc S hs
  rw [eval_comp,eval_add]
  obtain ⟨hk,ht⟩ := trajectory_size U v hc
  have hm : S.2 ∈ points U v (inputBits U v) := by
    rw [← trajectory_centers]
    exact List.mem_map_of_mem hs
  apply raw_size S _ ((Nat.le_add_right _ _).trans (hk.trans (Nat.le_add_right _ _)))
    (enlarge (ht S hs) (Nat.le_add_right _ _))
  intro i
  exact (to_height _).trans ((hf U v hc S.2 hm i).trans (Nat.le_add_left _ _))

end FlatnessBits.UpdateSize
