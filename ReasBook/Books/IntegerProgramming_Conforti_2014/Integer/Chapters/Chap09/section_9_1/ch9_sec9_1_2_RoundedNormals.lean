/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedTable

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

attribute [local irreducible] BallObjective.oracle

theorem normal_entry (p : BallCut.Plane n) (i : Index n) :
    EncodingSize.rational (BallSpace.coeff p i) ≤ (BallCut.encode p).length + 2 := by
  have rowBound (x : Fin n → ℚ) (j : Fin n) :
      EncodingSize.rational (x j) ≤ EncodingSize.rationalVector x :=
    Finset.single_le_sum (f := fun a => EncodingSize.rational (x a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := (size_bounds p.1 p.2.1).1
  unfold rational_linear_system_encoding_size at h
  rw [BallCut.encode,List.length_append,SystemFrames.frame_length]
  obtain ⟨i,_|j⟩ := i
  · change EncodingSize.rational (p.2.1 i) ≤ _
    have := rowBound p.2.1 i
    omega
  · have hr : EncodingSize.rationalVector (p.1 i) ≤ rational_matrix_encoding_size p.1 :=
      Finset.single_le_sum (f := fun t => EncodingSize.rationalVector (p.1 t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := rowBound (p.1 i) j
    by_cases hij : i < j
    · simp only [BallSpace.coeff,BallSpace.pack,mat,Matrix.of_apply,if_pos hij,show EncodingSize.rational 0 = 2 by decide]
      omega
    · simp only [BallSpace.coeff,BallSpace.pack,mat,Matrix.of_apply,if_neg hij]
      omega

theorem normal_uniform : ∃ f : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    ∀ z ∈ points U v (inputBits U v), ∀ i,
    EncodingSize.rational (normalAt U v z i) ≤ f.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := BallObjective.measured
  refine ⟨p.comp peakPoly + 2,?_⟩
  intro r d U v hc z hz i
  have hw := width_uniform U v hc
  have hn := DirectionCharge.dimension U v hc
  have ht : 2 ≤ pointWidth d (inputBits U v) := by unfold pointWidth width; omega
  have hx : AxisInner.size U v (mat z) (vec z) ≤
      peakPoly.eval (rational_linear_system_encoding_size U v) := by
    apply (one_packet U v ht (point_length U v _ z hz)).trans
    simp only [peakPoly,eval_mul,eval_add,eval_X]
    gcongr
  obtain ⟨t,he,hb⟩ := hp U v (mat z) (vec z)
  rw [eval_add,eval_comp,eval_ofNat]
  apply (normal_entry (BallObjective.answer U v (mat z) (vec z)) i).trans
  exact Nat.add_le_add ((he.2.1.le.trans (Nat.le_add_left _ _)).trans
    (hb.trans (evalMono _ hx))) le_rfl

end FlatnessBits.Rounded
