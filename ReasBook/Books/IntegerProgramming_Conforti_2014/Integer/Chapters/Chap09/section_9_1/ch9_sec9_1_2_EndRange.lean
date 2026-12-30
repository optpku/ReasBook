/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndSigned

namespace FlatnessBits.EndRange
open BitRoutine Binary FieldOps IntegerRows IntegerElim EndRows EndLimit EndSigned
open RowCombine (atField got)
open ScaledInequality (fields)
open DescentPacket (framed wrap)
open GraphJoin (together concat)
attribute [local irreducible] down
variable {x y : Row 1}

def rhs := atField (0 : Fin 2)
def divisor := atField (Fin.last 0).succ
def lower := neg (down rhs (neg divisor))
def upper := down rhs divisor

theorem ceil (hx : pivot x < 0) :
    lower.Emits (fields x) (integer ⌈ratio x⌉) := by
  have h := rounded (got x 0) (negated (got x (Fin.last 0).succ)) (neg_pos.mpr hx)
  have he : (x 0 : ℚ) / ↑(-pivot x) = -ratio x := by rw [Int.cast_neg,div_neg_eq_neg_div,ratio]
  change (down rhs (neg divisor)).Emits (fields x) (integer ⌊(x 0 : ℚ) / ↑(-pivot x)⌋) at h
  rw [he,Int.floor_neg] at h
  simpa only [neg_neg,EndRange.lower] using negated h

theorem floor (hy : 0 < pivot y) :
    upper.Emits (fields y) (integer ⌊ratio y⌋) :=
  rounded (got y 0) (got y (Fin.last 0).succ) hy

def bounds (l r : ℚ) := frame (integer ⌈l⌉) ++ integer ⌊r⌋
def both := together (peek.seq (lower.seq (wrap false)))
  (drop.seq (peek.seq upper))

theorem both_ok (hx : pivot x < 0) (hy : 0 < pivot y) :
    both.Emits (ends x y) (bounds (ratio x) (ratio y)) := by
  have h := peeked (fields y) []
  rw [List.append_nil] at h
  exact concat (chain (peeked _ _) (chain (ceil hx) (framed _)))
    (chain (dropped _ _) (chain h (floor hy)))

def routine (n : ℕ) := (DirectionBits.routine n).seq ((EndLimit.routine n).seq both)

theorem emitted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (d : Fin n → ℤ) {l r : ℚ} (he : Projection.extrema A b d = some (l,r)) :
    (routine n).Emits (DirectionBits.input A b d) (bounds l r) := by
  let s := Projection.project A b d
  obtain ⟨x,y,hx,hy,hl,hr,hh⟩ := EndLimit.pair (n := n) ⟨m+2,Graph.mat A d,Graph.rhs b⟩
  change ratio x = Interval.lo s.A s.b at hl
  change ratio y = Interval.hi s.A s.b at hr
  change Endpoints.bounds s.A s.b = some (l,r) at he
  unfold Endpoints.bounds at he
  dsimp only at he
  split at he
  · obtain ⟨el,er⟩ := Prod.mk.inj (Option.some.inj he)
    rw [← el,← er,← hl,← hr]
    exact chain (DirectionBits.emits A b d) (chain hh (both_ok hx hy))
  · contradiction

end FlatnessBits.EndRange
