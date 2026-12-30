/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverQuestion

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

def coordinates (z : Space n ℚ) (i : Fin n) :=
  z (i,none) :: List.ofFn (fun j : Fin n => z (i,some j))

theorem ordered (z : Space n ℚ) :
    List.ofFn (z ∘ numbering n) = (List.ofFn (coordinates z)).flatten := by
  change List.ofFn (n := n * (n+1)) _ = _
  rw [List.ofFn_mul]
  congr 2
  funext i
  rw [List.ofFn_succ]
  unfold coordinates
  congr 1
  · simp only [Function.comp_apply]
    apply congrArg z
    apply (numbering n).apply_eq_iff_eq_symm_apply.mpr
    apply Fin.ext
    change _ = (addressOf i none).val
    rw [first]
    simp [mul_comm]
  · apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply]
    apply congrArg z
    apply (numbering n).apply_eq_iff_eq_symm_apply.mpr
    apply Fin.ext
    change _ = (addressOf i (some j)).val
    rw [later]
    simp [mul_comm, add_comm]

theorem order_bits (z : Space n ℚ) :
    rationals (z ∘ numbering n) =
      (List.finRange n).flatMap fun i =>
        rational (z (i,none)) ++ rationals (fun j => z (i,some j)) := by
  rw [rationals, ordered, List.ofFn_eq_map]
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.flatten_cons, List.flatMap_append, ih, List.flatMap_cons,
      coordinates, List.flatMap_cons]
    rfl

end FlatnessBits.Driver
