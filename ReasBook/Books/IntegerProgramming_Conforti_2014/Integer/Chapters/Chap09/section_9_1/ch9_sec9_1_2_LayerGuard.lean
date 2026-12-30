/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairWidth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerFeed

/-! The layer test reads two ordinary signed integer fields. Padding
and both machine-word conversions are executed, even at divisor zero. -/
namespace FlatnessBits.LayerGuard
open Binary PairPadding LayerFeed

def split (xs : Bits) :=
  ReadDigits.trace ReadDigits.code (2*xs.length) ⟨3,xs,[],[]⟩

theorem separated (a b : Bits) :
    split (frame a ++ b) = some (a,b,3*a.length+2) := by
  exact ResidualFrame.payload a b [] _ (by
    rw [List.length_append,SystemFrames.frame_length]
    omega)

def load (xs : Bits) :=
  IndexedCode.evalCode WordReader.code xs (3*xs.length+4)

theorem loaded (w : ℕ) (z : ℤ) (hw : z.natAbs.size ≤ w) :
    load (WordReader.input w z) = some (word w z,2*w+z.natAbs.size+4) := by
  rw [load,IndexedCode.exact_run]
  refine run_mono (WordReader.exact_execution w z hw) ?_
  simp only [WordReader.budget,WordReader.input,List.length_append,List.length_replicate,
    integer,List.length_cons,natural_length]
  omega

def words (xs : Bits) : Option ((Bits × Bits) × ℕ) := do
  let (zs,t) ← IndexedCode.evalCode code xs (7*xs.length)
  let (a,b,u) ← split zs
  let (p,v) ← load a
  let (q,w) ← load b
  return ((p,q),t+u+v+w)

def ticks (x y : ℤ) :=
  let w := width x y
  time x.natAbs.size y.natAbs.size + (3*(WordReader.input w x).length+2) +
    (2*w+x.natAbs.size+4) + (2*w+y.natAbs.size+4)

theorem padding (x y : ℤ) :
    IndexedCode.evalCode code (input x y) (7*(input x y).length) =
      some (padded x y,time x.natAbs.size y.natAbs.size) := by
  rw [IndexedCode.exact_run]
  refine run_mono (execution x y) ?_
  simp only [input,List.length_append,integer,List.length_cons,natural_length,time]
  omega

theorem operands (x y : ℤ) :
    words (input x y) =
      some ((word (width x y) x,word (width x y) y),ticks x y) := by
  have hx : x.natAbs.size ≤ width x y := by unfold width; omega
  have hy : y.natAbs.size ≤ width x y := by unfold width; omega
  simp only [words,padding,padded,Option.bind_eq_bind,Option.bind_some,separated,
    loaded _ x hx,loaded _ y hy]
  rfl

theorem tick_limit (x y : ℤ) : ticks x y ≤ 30 * width x y := by
  simp only [ticks, time, WordReader.input, integer, List.length_append, List.length_cons,
    natural_length, List.length_replicate, width]
  omega

def check (xs : Bits) := feed (words xs) fun p ↦ DividesWord.test p.1 p.2

theorem checked (g : ℕ) (j : ℤ) :
    check (input g j) = some (decide ((g : ℤ) ∣ j),
      ticks g j + DividesWord.cost (width g j) g) := by
  have hg : g.size + 1 ≤ width g j := by simp only [width, Int.natAbs_natCast]; omega
  have hj : EncodingSize.integer j ≤ width g j := by rw [EncodingSize.integer_eq,width]; omega
  rw [check,operands,feed,Option.bind_some]
  dsimp only
  rw [DividesWord.execution _ _ _ hg hj]
  rfl

def prepare (g : ℕ) (j : ℤ) :=
  PlainTape.finish (PlainTape.signed j ∘ PlainTape.signed g)

def test (g : ℕ) (j : ℤ) := pay (prepare g j).2 (check (prepare g j).1)

theorem tested (g : ℕ) (j : ℤ) :
    test g j = some (decide ((g : ℤ) ∣ j),
      (prepare g j).2 + (ticks g j + DividesWord.cost (width g j) g)) := by
  have h : (prepare g j).1 = input g j :=
    (PlainTape.flushed (PlainTape.join (PlainTape.int_ok g) (PlainTape.int_ok j))).output
  rw [test,h,checked]
  rfl

theorem compare (g : ℕ) (j : ℤ) : Same (DividesWord.run g j) (test g j) := by
  have he : g.size + 1 + (j.natAbs.size + 1) = width g j := by
    simp only [width,Int.natAbs_natCast]; omega
  have hg : g.size + 1 ≤ width g j := by omega
  have hj : EncodingSize.integer j ≤ width g j := by rw [EncodingSize.integer_eq]; omega
  have hx : (prepare g j).2 ≤ 8*(input g j).length+3 :=
    (PlainTape.flushed (PlainTape.join (PlainTape.int_ok g) (PlainTape.int_ok j))).bounds.2
  have hl : (input g j).length = 2 * width g j := by
    simp only [input,List.length_append,integer,List.length_cons,natural_length,width]
    omega
  refine .inr ⟨_,DividesWord.cost (width g j) g,_,?_, tested g j, ?_⟩
  · rw [DividesWord.run,he,DividesWord.execution _ _ _ hg hj]
  · have h := tick_limit g j
    unfold DividesWord.cost WordMagnitude.cost WordMagnitude.negCost
    omega

end FlatnessBits.LayerGuard
