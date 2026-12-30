/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SimplexNormalize

namespace FlatnessBits.TrialBits
open Binary BitRoutine GraphJoin RowProduct
open FieldBranch (tag tagged)
open MatrixCommit (copyBits copy_spec)
open VertexFeasible (flip flipped)
attribute [local irreducible] GaugeProduct.difference
variable {α : Type} {a b : BitRoutine} {s : Bits} {x y : ℚ}

def bit (u : Bool) := tag u erase

theorem value (u : Bool) (s : Bits) : (bit u).Emits s [u] := tagged u (a := erase) ⟨1,rfl⟩

def every (f : BitRoutine) := (RecordBroadcast.each f).seq RowBounded.allTrue

theorem all (g : α → Bits) (xs : List α) (p : α → Bool) {f : BitRoutine}
    (h : ∀ x, f.Emits (g x) [p x]) : (every f).Emits (items g xs) [xs.all p] := by
  have he := RecordBroadcast.traverse g (fun x => [p x]) xs h
  have e : xs.flatMap (fun i => [p i]) = xs.map p := by clear he; induction xs <;> simp_all
  rw [e] at he
  refine chain he ?_
  have u := run_mono (UniformBits.execution true (xs.map p)) (UniformBits.bound true _)
  have eq : (xs.map p).all (fun t => t == true) = xs.all p := by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  rw [eq] at u
  exact ⟨_,u⟩

def le (a b : BitRoutine) :=
  (GaugeProduct.difference b a).seq (VertexConstraint.sign.seq flip)

theorem compare (ha : a.Emits s (rational x)) (hb : b.Emits s (rational y)) :
    (le a b).Emits s [decide (x ≤ y)] := by
  have h := chain (GaugeProduct.minus hb ha)
    (chain (VertexConstraint.negative _) (flipped _))
  simpa only [le,sub_neg,← decide_not,not_lt] using h

def sqr (a : BitRoutine) := GaugeProduct.product a a

theorem squared (ha : a.Emits s (rational x)) : (sqr a).Emits s (rational (x ^ 2)) := by
  rw [sq]
  exact GaugeProduct.times ha ha

end FlatnessBits.TrialBits
