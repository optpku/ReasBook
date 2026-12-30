/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortIndex
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MatrixCommit

namespace FlatnessBits.PortPoint
open Binary BranchTape LiftPath ResidualStorage FieldBranch BitRoutine
variable {k : ℕ}

def raw (k : ℕ) : BitRoutine where
  code := RawRecord.code false k
  fuel := fun n => 16*n
  polynomial := ⟨16*Polynomial.X,by intro n; simp⟩

theorem word (r : Residual k) (tail : Bits) :
    (raw k).Emits (record r ++ tail) (FrameCursor.word r.ellipsoid) := by
  obtain ⟨t,_,_,h⟩ := RawRecord.execution r
  exact ⟨t, by simpa [raw,RawRecord.solver] using h tail⟩

def payload (k : ℕ) := (raw k).seq (branch GraphJoin.erase MatrixCommit.copyBits)

theorem extracted (r : Residual k) {xs : Bits} (he : r.ellipsoid = some xs) :
    (payload k).Emits (record r) xs := by
  have h := word r []
  rw [List.append_nil,he] at h
  exact chain h (selected _ _ true (MatrixCommit.copy_spec xs))

/-- Given the framed point and the record, produce the tagged replay
request. Both the point and the path come from the input tape. -/
def point (k : ℕ) :=
  tag false (GraphJoin.together (FieldOps.drop.seq (PortIndex.routine k)) FieldOps.peek)

theorem replay (r : Residual k) (bs : Bits) :
    (point k).Emits (frame bs ++ record r) (false :: (PortIndex.header r.path ++ bs)) := by
  have h := PortIndex.parsed r []
  rw [List.append_nil] at h
  exact tagged false (GraphJoin.concat (chain (FieldOps.dropped _ _) h) (FieldOps.peeked _ _))

def select (k : ℕ) (children : BitRoutine) :=
  branch GraphJoin.erase (branch (point k) (tag true children))

theorem hit (r : Residual k) (bs : Bits) (children : BitRoutine) :
    (select k children).Emits (frame (false :: bs) ++ record r)
      (false :: (PortIndex.header r.path ++ bs)) :=
  selected _ _ true (selected _ _ false (replay r bs))

theorem split {children : BitRoutine} {bs tail out : Bits}
    (h : children.Emits (frame bs ++ tail) out) (k : ℕ) :
    (select k children).Emits (frame (true :: bs) ++ tail) (true :: out) :=
  selected _ _ true (selected _ _ true (tagged true h))

def machine (k : ℕ) (ell children : BitRoutine) :=
  duplicate.seq ((head true ((payload k).seq ell)).seq (select k children))

theorem routed {ell children : BitRoutine} {xs ys out : Bits} {r : Residual k}
    (he : r.ellipsoid = some xs) (h : ell.Emits xs ys)
    (hs : (select k children).Emits (frame ys ++ record r) out) :
    (machine k ell children).Emits (record r) out :=
  chain (dup _) (chain (first true _ (chain (extracted r he) h)) hs)

end FlatnessBits.PortPoint
