/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GaugeCheck
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CramerIdentity
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList

namespace FlatnessBits.VertexQuotient
open Binary BitRoutine RowArithmetic GraphJoin
open MatrixCommit (copyBits copy_spec)
open FieldBranch (branch selected)
attribute [local irreducible] EndSigned.neg CutFraction.normalize GaugeProduct.product
variable {a b : BitRoutine} {s : Bits} {x y : ℚ}

def inverse :=
  (together (num.seq ChildRestore.flag) copyBits).seq
    (branch (CutFraction.normalize den num)
      (CutFraction.normalize (EndSigned.neg den) (EndSigned.neg num)))

theorem inverted (q : ℚ) (h : q ≠ 0) : inverse.Emits (rational q) (rational q⁻¹) := by
  have hn : q.num ≠ 0 := by simpa using h
  have he := chain (numerator q) (RowFilter.sign_bit _)
  refine chain (concat he (copy_spec _)) ?_
  by_cases hl : q.num < 0
  · rw [decide_eq_true hl]
    have u := LineFraction.normalized (EndSigned.negated (denominator q))
      (EndSigned.negated (numerator q)) (neg_pos.mpr hl)
    rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq,Int.cast_natCast,
      ← inv_div,Rat.num_div_den] at u
    exact selected _ _ true u
  · rw [decide_eq_false hl]
    have u := LineFraction.normalized (denominator q) (numerator q) (by omega)
    rw [Int.cast_natCast,← inv_div,Rat.num_div_den] at u
    exact selected _ _ false u

def divide (a b : BitRoutine) := GaugeProduct.product a (b.seq inverse)

theorem divided (ha : a.Emits s (rational x)) (hb : b.Emits s (rational y)) (hy : y ≠ 0) :
    (divide a b).Emits s (rational (x / y)) := by
  rw [div_eq_mul_inv]
  exact GaugeProduct.times ha (chain hb (inverted y hy))

def nonzero := num.seq VectorNonzero.routine

theorem checked (q : ℚ) : nonzero.Emits (rational q) [decide (q ≠ 0)] := by
  simpa only [nonzero,ne_eq,Rat.num_eq_zero] using chain (numerator q) (RowFilter.not_zero _)

def literal (q : ℚ) := erase.seq (AttachWord.routine (rational q))

theorem constantQ (q : ℚ) (s : Bits) : (literal q).Emits s (rational q) := by
  have h : erase.Emits s [] := ⟨1,rfl⟩
  simpa only [literal,List.append_nil] using chain h (AttachWord.emits (rational q) [])

end FlatnessBits.VertexQuotient
