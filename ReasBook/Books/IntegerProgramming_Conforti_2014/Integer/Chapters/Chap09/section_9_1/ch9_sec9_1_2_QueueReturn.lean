/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathReturn

/-! Exercise 9.10. Save a copy of the queue before searching for a
terminal record. The result has one control bit followed by either the
tagged point or the original queue. Both branches pay for the copy. -/
namespace FlatnessBits.QueueReturn
open Binary FieldBranch LiftPath BranchTape ResidualStorage
variable {k : ℕ}

def wire : Sum Bits Bits → Bits
  | .inl ys => false :: ys
  | .inr xs => true :: xs

def pick := branch (tag false (tag false FieldOps.peek)) (tag true FieldOps.drop)
def unpack := branch GraphJoin.erase pick

theorem found (ys xs : Bits) :
    unpack.Emits (frame (false :: ys) ++ xs) (false :: false :: ys) := by
  exact selected _ _ true (selected _ _ false
    (tagged false (tagged false (FieldOps.peeked ys xs))))

theorem absent (xs : Bits) : unpack.Emits (frame [true] ++ xs) (true :: xs) := by
  exact selected _ _ true (selected _ _ true (tagged true (FieldOps.dropped [] xs)))

def machine (k : ℕ) :=
  BitRoutine.duplicate.seq ((BitRoutine.head true (PathLeaf.machine k)).seq unpack)

theorem emitted (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    ∃ y t, FrameCursor.scan k (encode rs) h = some (y,t) ∧
      (machine k).Emits (encode rs) (wire (PackedLeaf.package (encode rs) y)) := by
  obtain ⟨z,u,t,hr,hs,_⟩ := FrameCursor.scan_cost rs h
  obtain ⟨_,hp⟩ := PathLeaf.certified k
  obtain ⟨a,b,c,ha,hc,_⟩ := hp rs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hr))
  rw [IndexedCode.compute,IndexedCode.exact_run] at hc
  have hh := BitRoutine.first true (encode rs) (a:=PathLeaf.machine k) ⟨_,hc⟩
  refine ⟨_,_,hs,BitRoutine.chain (BitRoutine.dup _) (BitRoutine.chain hh ?_)⟩
  cases a with
  | none => exact absent _
  | some x => exact found (vector x) _

def extract (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (b,ys,t) ← TagReader.tag xs
  return (if b then .inr ys else .inl ys,t)

theorem extracted (y : Sum Bits Bits) : extract (wire y) = some (y,1) := by
  cases y <;> rfl

def process (k : ℕ) (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (ys,t) ← IndexedCode.compute (machine k) xs
  let (z,u) ← extract ys
  return (z,t+u)

theorem timed (xs : Bits) (h : PackedLeaf.Valid k xs) :
    ∃ y t c, FrameCursor.scan k xs h = some (y,t) ∧
      process k xs = some (PackedLeaf.package xs y,c) ∧
      (wire (PackedLeaf.package xs y)).length < c ∧ c ≤ (machine k).fuel xs.length + 1 := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨y,t,hy,he⟩ := emitted rs ⟨rs,rfl⟩
  obtain ⟨c,hc,hl,hb⟩ := IndexedCode.measured he
  refine ⟨_,_,c+1,hy,?_,by omega,by omega⟩
  simp only [process,hc,Option.bind_eq_bind,Option.bind_some,extracted,Option.pure_def]

theorem writer {α : Type} (f : α → QueueFields.Output) (xs : List α) :
    (WireWriter.collect f xs).1.length < (WireWriter.collect f xs).2 := by
  cases xs with
  | nil => simp [WireWriter.collect,RoutineRun.attached]
  | cons a as =>
    simp only [WireWriter.collect,WireWriter.join,WireJoin.result,List.reverse_nil,
      List.nil_append,List.length_append]
    omega

end FlatnessBits.QueueReturn
