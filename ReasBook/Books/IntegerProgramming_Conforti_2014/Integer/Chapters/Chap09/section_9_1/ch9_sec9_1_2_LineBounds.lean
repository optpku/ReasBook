/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineFraction

namespace FlatnessBits.LineBounds
open Binary BitRoutine RowArithmetic GraphJoin FieldOps IntegerElim IntegerRows
open EndLimit (ends)
open LineFraction (shape middle midpoint inverse_radius)
open EndRows (ratio)
open RowCombine (got)
open ScaledInequality (fields)
attribute [local irreducible] shape middle EndSigned.neg

def leftNum := peek.seq (EndSigned.neg EndRange.rhs)
def leftDen := peek.seq (EndSigned.neg EndRange.divisor)
def rightNum := (drop.seq peek).seq EndRange.rhs
def rightDen := (drop.seq peek).seq EndRange.divisor
def data := together (shape leftNum leftDen rightNum rightDen)
  (middle leftNum leftDen rightNum rightDen)
def codes (l r : ℚ) := rational (2 * (r - l)⁻¹) ++ rational ((l + r) / 2)

theorem read {x y : Row 1} (hx : pivot x < 0) (hy : 0 < pivot y)
    (h : ratio x < ratio y) : data.Emits (ends x y) (codes (ratio x) (ratio y)) := by
  have hl := peeked (fields x) (frame (fields y))
  have hr := peeked (fields y) []
  rw [List.append_nil] at hr
  have hu := chain (dropped (fields x) _) hr
  have a : leftNum.Emits (ends x y) (integer (-x 0)) :=
    chain hl (EndSigned.negated (got x 0))
  have b : leftDen.Emits (ends x y) (integer (-pivot x)) :=
    chain hl (EndSigned.negated (got x (Fin.last 0).succ))
  have c : rightNum.Emits (ends x y) (integer (y 0)) := chain hu (got y 0)
  have d : rightDen.Emits (ends x y) (integer (pivot y)) :=
    chain hu (got y (Fin.last 0).succ)
  have he : ratio x = ((-x 0 : ℤ) : ℚ) / ((-pivot x : ℤ) : ℚ) := by
    rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq,ratio]
  rw [he,ratio] at h ⊢
  unfold data codes
  exact concat (inverse_radius a b c d (neg_pos.mpr hx) hy h)
    (midpoint a b c d (neg_pos.mpr hx) hy)

def routine := (EndLimit.routine 0).seq (data.seq (AttachWord.routine (natural 1 ++ natural 1)))

theorem emitted {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)
    (hf : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    routine.Emits (system A b) (Interval.rounded A b) := by
  obtain ⟨x,y,hx,hy,hl,hr,hh⟩ := EndLimit.pair (n := 0) ⟨m,A,b⟩
  change ratio x = Interval.lo A b at hl
  change ratio y = Interval.hi A b at hr
  have h := Interval.strict A b hc hf
  rw [← hl,← hr] at h
  have he := read hx hy h
  rw [hl,hr] at he
  have eq : Interval.rounded A b =
      (natural 1 ++ natural 1) ++ codes (Interval.lo A b) (Interval.hi A b) := by
    norm_num [Interval.rounded,system,rationals,List.ofFn_succ,FlatnessGeometry.innerMatrix,
      Interval.outer,Interval.center,codes,List.append_assoc]
  rw [eq]
  exact chain hh (chain he (AttachWord.emits _ _))

theorem correct : ∃ p : Solver, RoundingCorrect p 1 := by
  obtain ⟨p,hp⟩ := routine.polynomial
  exact ⟨⟨routine.code,p⟩,Interval.rounding_of_emission
    (fun A b hf hc => to_solver p hp (emitted A b hf hc))⟩

end FlatnessBits.LineBounds
