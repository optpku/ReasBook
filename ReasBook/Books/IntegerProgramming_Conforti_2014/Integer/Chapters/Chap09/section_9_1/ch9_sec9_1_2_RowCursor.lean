/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowAccess

/-! A unary row cursor. Starting writes the empty-frame delimiter.
Advancing adds one tagged bit in front of the old address. -/
namespace FlatnessBits.RowCursor
open RowAccess (indexed)
open ProgramChain (Steps step stop)

def code (inc : Bool) : Program :=
  [.emit inc (if inc then 1 else 2), .emit true 2,
   .pop false 5 3 4, .emit false 2, .emit true 2, .halt]

def start (xs : Bits) := run (code false) xs (2*xs.length+3)
def advance (xs : Bits) := run (code true) xs (2*xs.length+4)

private theorem copy (inc : Bool) (xs acc : Bits) :
    execute (code inc) (2*xs.length+2) ⟨2,xs,[],acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.append_nil]
    rfl
  | cons b xs ih =>
    have hs : Steps (code inc) ⟨2,b::xs,[],acc⟩ ⟨2,xs,[],b::acc⟩ 2 := by
      refine step (i := .pop false 5 3 4) rfl rfl ?_
      cases b
      · exact step (i := .emit false 2) rfl rfl stop
      · exact step (i := .emit true 2) rfl rfl stop
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hs (ih _)

theorem start_exact (xs : Bits) : start xs = some (indexed 0 xs,2*xs.length+3) := by
  have hs : Steps (code false) ⟨0,xs,[],[]⟩ ⟨2,xs,[],[false]⟩ 1 :=
    step (i := .emit false 2) rfl rfl stop
  exact hs (copy false xs _)

theorem advance_exact (xs : Bits) : advance xs = some (true::true::xs,2*xs.length+4) := by
  have hs : Steps (code true) ⟨0,xs,[],[]⟩ ⟨2,xs,[],[true,true]⟩ 2 :=
    step (i := .emit true 1) rfl rfl (step (i := .emit true 2) rfl rfl stop)
  exact hs (copy true xs _)

theorem start_spec (xs : Bits) :
    ∃ t, start xs = some (indexed 0 xs,t) ∧ t ≤ 2*xs.length+4 :=
  ⟨_,start_exact xs,Nat.le_succ _⟩

theorem advance_spec (i : ℕ) (xs : Bits) :
    ∃ t, advance (indexed i xs) = some (indexed (i+1) xs,t) ∧
      t ≤ 2*(indexed i xs).length+4 := by
  refine ⟨_,?_,le_rfl⟩
  simpa only [indexed,List.replicate_succ,Binary.frame,List.cons_append]
    using advance_exact (indexed i xs)

end FlatnessBits.RowCursor
