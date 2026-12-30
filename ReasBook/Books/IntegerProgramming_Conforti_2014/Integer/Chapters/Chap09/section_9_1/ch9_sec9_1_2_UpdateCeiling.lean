/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateSqrt

namespace FlatnessBits.UpdateRoot
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)

open Central AxisCost Polynomial
attribute [local irreducible] machine RowArithmetic.mul RowDigit.add CutFraction.normalize

def radicand := RowArithmetic.mul num den
def top := RowDigit.add (radicand.seq machine) (constInt 1)
def pair := RowDigit.combine top den
def routine := pair.seq (CutFraction.normalize peek FieldOps.drop)

theorem radicand_ok (q : ℚ) (h : 0 ≤ q) :
    radicand.Emits (rational q) (integer (↑(q.num.toNat * q.den))) := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h
  rw [Nat.cast_mul,Int.toNat_of_nonneg hn]
  exact multiplied (numerator q) (denominator q)

theorem top_ok (q : ℚ) (h : 0 ≤ q) :
    top.Emits (rational q) (integer (↑((q.num.toNat * q.den).sqrt + 1 : ℕ))) := by
  rw [Nat.cast_add,Nat.cast_one]
  exact RowDigit.sum (chain (radicand_ok q h) (sqrt_ok _)) (constant 1 _)

theorem ceiling_ok (q : ℚ) (h : 0 ≤ q) :
    routine.Emits (rational q) (rational (ceilingRoot q)) := by
  let a := (q.num.toNat * q.den).sqrt + 1
  have he : pair.Emits (rational q) (frame (integer a) ++ integer q.den) :=
    concat (chain (top_ok q h) (framed _)) (denominator q)
  apply chain he
  have hd := CutFraction.reduced (peeked (integer a) (integer q.den))
    (dropped _ _) q.den_ne_zero
  rw [Int.cast_natCast] at hd
  exact hd

attribute [local irreducible] routine

theorem measured : ∃ f : Polynomial ℕ, ∀ q : ℚ, 0 ≤ q →
    ∃ t, Trace routine (rational q) (rational (ceilingRoot q)) t ∧
      (rational q).length + t ≤ f.eval (EncodingSize.rational q) := by
  obtain ⟨a,ha⟩ := routine.polynomial
  refine ⟨(X + a).comp (2 * X + 1),?_⟩
  intro q h
  obtain ⟨t,ht,hb⟩ := exact_steps (ceiling_ok q h)
  refine ⟨t,ht,?_⟩
  have he (l : ℕ) : (2 * X + 1 : Polynomial ℕ).eval l = 2 * l + 1 := by simp
  rw [eval_comp,he,← rational_length,eval_add,eval_X,ha]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.UpdateRoot
