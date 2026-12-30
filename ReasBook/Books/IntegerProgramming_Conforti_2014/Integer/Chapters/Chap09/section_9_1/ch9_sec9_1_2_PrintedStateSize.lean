/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedBasisSize

namespace FlatnessBits.PrintedStateSize
open Conforti96 RationalSweep RationalAdjacent PrintedHistory PrintedTermination
open PrintedBasisSize RestoreSize Polynomial SharpState
attribute [local irreducible] matrixAt
variable {n : ℕ} (B : RationalBasis n)

theorem reached (U : Change n) (t : ℕ) :
    atRound B U (t + 1) =
      match pick B (tested B U t) with
      | none => atRound B U t
      | some i => PrintedRun.interchange (tested B U t) i := by
  induction t generalizing U with
  | zero => rw [atRound]; rfl
  | succ t ih =>
    rw [atRound]
    cases h : pick B (sweep B U n) with
    | none => simp only [tested,atRound,h]
    | some i =>
      simp only [tested,atRound,h]
      exact ih _

theorem state_bound {p : Polynomial ℕ}
    (hp : ∀ j, matrixSize (matrixAt B j) ≤ p.eval B.encodingSize) (t : ℕ) :
    matrixSize (atRound B 1 t) ≤ p.eval B.encodingSize := by
  induction t with
  | zero =>
    have h := hp 0
    rw [matrixAt] at h
    exact h
  | succ t ih =>
    rw [reached]
    split
    · exact ih
    · rw [WordPrintedLimit.swap_size]
      have h := hp (t + 1)
      rw [matrixAt] at h
      exact h

/-- Length of the actual input to each sweep, including the carried center. -/
theorem width : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (a : Fin d → ℚ) (t : ℕ),
    (state (atRound M 1 t) M.basisMatrix a).length ≤
      p.eval (rational_linear_system_encoding_size M.basisMatrix a) := by
  obtain ⟨p,hp⟩ := matrices
  refine ⟨16 * p + 4 * (X * X) + 2 * X + 1 + (5 * X + 2 * X + 2),?_⟩
  intro d M a t
  let l := rational_linear_system_encoding_size M.basisMatrix a
  have hm : M.encodingSize ≤ l := Nat.le_add_right _ _
  have hd := (PrintedLength.dimension M).trans hm
  have hs := (state_bound M (hp M) t).trans (evalMono p hm)
  have hi := (size_bounds M.basisMatrix a).2
  have he : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hx := Nat.mul_le_mul hd hd
  rw [SharpState.size]
  simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  unfold l at *
  omega

/-- The sum counts the initial state and each later input exactly once.
It is a bound on bits presented to rounds, not a time bound for the body. -/
theorem cumulative : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (a : Fin d → ℚ),
    (∑ t ∈ Finset.range (index M), (state (atRound M 1 t) M.basisMatrix a).length) ≤
      p.eval (rational_linear_system_encoding_size M.basisMatrix a) := by
  obtain ⟨p,hp⟩ := width
  obtain ⟨q,hq⟩ := iterations
  refine ⟨q * p,?_⟩
  intro d M a
  have hm : M.encodingSize ≤ rational_linear_system_encoding_size M.basisMatrix a :=
    Nat.le_add_right _ _
  rw [eval_mul]
  refine (Finset.sum_le_sum (s := Finset.range (index M)) (fun i _ => hp M a i)).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((hq M).trans (evalMono q hm))

end FlatnessBits.PrintedStateSize
