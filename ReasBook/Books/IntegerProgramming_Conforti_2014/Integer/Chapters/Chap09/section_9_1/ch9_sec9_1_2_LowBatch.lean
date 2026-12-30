/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowTable

namespace FlatnessBits.LowBatch
open Binary LowPacket BranchTape
open ChildBatch (prefixWord assembled)
open QueueFields (Output)
variable {k d : ℕ}

/-- The previous packet is not rebuilt at every append. Drain
the reversed buffer once, after the last row. -/
def prepare (p : Output) (rs : Queue d) : Output :=
  let b := LowTable.rows rs (LowBuffer.enclose p.1 ([], p.2))
  WireJoin.move b.1 [] b.2

theorem prepared (p : Output) (rs : Queue d) :
    (prepare p rs).1 = input p.1 rs ∧
      p.2 + 5 * (input p.1 rs).length + 3 ≤ (prepare p rs).2 ∧
      (prepare p rs).2 ≤ p.2 + 8 * (input p.1 rs).length + 2 := by
  obtain ⟨t, ht, hl, hu⟩ := LowTable.rows_ok rs
  simp only [prepare, ht, LowBuffer.enclose, LowBuffer.framed, List.append_nil, WireJoin.move_eq,
    List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse, input,
    SystemFrames.frame_length, List.length_nil]
  exact ⟨True.intro, by omega, by omega⟩

theorem debit (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1) :
    (prepare p rs).2+1 ≤ 66*(assembled p.1 rs).length+12 ∧
    66*(assembled p.1 rs).length+12 ≤ ChildBudget.debit (assembled p.1 rs).length := by
  have hl := (ChildBatch.compact p rs hn).1
  have hx := size p.1 rs hn
  have hu := (prepared p rs).2.2
  refine ⟨by omega, ?_⟩
  generalize (assembled p.1 rs).length = n
  simp only [ChildBudget.debit]
  have h := Nat.mul_le_mul_left (8*n) (show 27 ≤ 16*(8*n)*(8*n)+20*(8*n)+27 by omega)
  omega

def process (k : ℕ) (w : Output) : Option (Sum Bits Bits × ℕ) := do
  let (ys, t) ← IndexedCode.compute (machine k) w.1
  let (z, u) ← QueueReturn.extract ys
  return (z, w.2+t+u)

def start (rs : Queue k) := process k (prepare ([], 0) rs)

def children (k : ℕ) (s : SystemReader.Input) (xs : Bits)
    (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  process k (prepare (prefixWord k s xs h rs) rs)

end FlatnessBits.LowBatch
