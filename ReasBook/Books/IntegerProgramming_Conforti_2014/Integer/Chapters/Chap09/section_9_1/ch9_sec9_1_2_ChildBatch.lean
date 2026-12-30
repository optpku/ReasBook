/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildPrep

namespace FlatnessBits.ChildBatch
open ChildPacket ChildPrep BranchTape LiftPath SystemReader Polynomial
open QueueFields (Output)

def machine (k : ℕ) := ChildPacket.machine.seq (QueueReturn.machine k)

def prepare (p : Output) {d : ℕ} (rs : Queue d) : Output :=
  let r := rows rs
  let w := WireJoin.assemble p.1 r.1
  (w.1, p.2+r.2+w.2)

def process (k : ℕ) (w : Output) : Option (Sum Bits Bits × ℕ) := do
  let (ys, t) ← IndexedCode.compute (machine k) w.1
  let (z, u) ← QueueReturn.extract ys
  return (z, w.2+t+u)

def start {k : ℕ} (rs : Queue k) := process k (prepare ([], 0) rs)

/-- There is no parent to copy if no child was generated. -/
def prefixWord (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    Output := match rs with
  | [] => ([], 0)
  | _::_ => PathSlice.read s.n k xs h

def children (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  process k (prepare (prefixWord k s xs h rs) rs)

def assembled (p : Bits) {d : ℕ} (rs : Queue d) :=
  (cells rs).flatMap (ChildStream.emit p)

theorem compact {d : ℕ} (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = []) :
    p.1.length ≤ (assembled p.1 rs).length ∧
    (rawRows rs).length ≤ 8*(assembled p.1 rs).length := by
  rw [assembled, growth]
  have := size_rows rs
  cases rs with
  | nil => rw [hn rfl];simp [rawRows, ResidualStorage.encode]
  | cons a rs => rw [List.length_cons, Nat.succ_mul];omega

noncomputable def overhead : Polynomial ℕ :=
  (QueueBuild.limit rowBound).comp (8*X) + 25*X+10

theorem prepared {d : ℕ} (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = [])
    (ht : p.2 ≤ 2 * p.1.length + 1) :
    (prepare p rs).1 = input p.1 rs ∧
      (prepare p rs).2+1 ≤ overhead.eval (assembled p.1 rs).length := by
  obtain ⟨u, hu, hb⟩ := ChildPrep.prepared rs
  obtain ⟨hl, hr⟩ := compact p rs hn
  have hv := hb.trans (evalMono _ hr)
  simp only [prepare, hu, WireJoin.assemble_eq, QueueOutput.assembled, input, overhead,
    eval_add, eval_comp, eval_mul, eval_ofNat, eval_X]
  exact ⟨True.intro, by omega⟩

theorem emitted {d k : ℕ} (p : Bits) (rs : Queue d) (h : PackedLeaf.Valid k (assembled p rs)) :
    ∃ y t, FrameCursor.scan k (assembled p rs) h = some (y, t) ∧
      (machine k).Emits (input p rs) (QueueReturn.wire (PackedLeaf.package (assembled p rs) y)) := by
  obtain ⟨ts, he⟩ := h
  obtain ⟨y, t, hs, hq⟩ := QueueReturn.emitted ts ⟨ts, rfl⟩
  refine ⟨y, t, ?_, BitRoutine.chain (written p rs) ?_⟩
  · have e : ∀ (xs : Bits) (hx : PackedLeaf.Valid k xs), xs = ResidualStorage.encode ts →
        FrameCursor.scan k xs hx = some (y, t) := by rintro _ _ rfl; exact hs
    exact e _ _ he
  · change (QueueReturn.machine k).Emits (assembled p rs) _
    rw [he]
    exact hq

end FlatnessBits.ChildBatch
