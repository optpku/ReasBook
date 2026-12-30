/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpChoice
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal

namespace FlatnessBits.OrthogonalRatioCode
open Binary BitRoutine VertexQuotient GraphJoin Conforti96.RationalOrthogonal
open FieldBranch (branch selected)
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] divide SimplexRows.dot
variable {s : Bits} {n : ℕ} {f g : BitRoutine} {x y : ℚ}

def quotient (a b : BitRoutine) :=
  (together (b.seq nonzero) copyBits).seq (branch (literal 0) (divide a b))

theorem total (hx : f.Emits s (rational x)) (hy : g.Emits s (rational y)) :
    (quotient f g).Emits s (rational (x / y)) := by
  refine chain (concat (chain hy (checked _)) (copy_spec _)) ?_
  by_cases h : y = 0
  · rw [decide_eq_false (not_not.mpr h), h, div_zero]
    exact selected _ _ false (constantQ _ _)
  · rw [decide_eq_true h]
    exact selected _ _ true (divided hx hy h)

abbrev Codes (n : ℕ) := Fin n → BitRoutine

def Emits (f : Codes n) (s : Bits) (x : Vec n) :=
  ∀ i, (f i).Emits s (rational (x i))

def ratioCode (u v : Codes n) :=
  quotient (SimplexRows.dot u v) (SimplexRows.dot v v)

theorem evaluated {u v : Codes n} {a b : Vec n}
    (ha : Emits u s a) (hb : Emits v s b) :
    (ratioCode u v).Emits s (rational (ratio a b)) :=
  total (SimplexRows.evaluated _ _ a b ha hb) (SimplexRows.evaluated _ _ b b hb hb)

end FlatnessBits.OrthogonalRatioCode
