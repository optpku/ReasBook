/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainFrame

namespace FlatnessBits.PlainTape
open LowBuffer LiftPath BranchTape
open QueueFields (Output)
open ChildPacket (cells)
open ChildStream (pack word)
variable {d : ℕ}

def rows : Queue d → Writer
  | [] => id
  | r::rs => rows rs ∘ (wrapField (body r) ∘ wrapField (header r.s))

inductive Rows : Queue d → Output → Output → Prop
  | nil (a) : Rows [] a a
  | cons (r : Residual d) {rs : Queue d} {a b c z : Output}
      (first : Sealed (header r.s) r.s.encode a b)
      (second : Sealed (body r) (ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid) b c)
      (rest : Rows rs c z) : Rows (r::rs) a z

theorem rows_ok (rs : Queue d) (a : Output) : Rows rs a (rows rs a) := by
  induction rs generalizing a with
  | nil => exact .nil _
  | cons r rs ih => exact .cons r (sealed (header_ok _) _) (sealed (body_ok _) _) (ih _)

theorem account {rs : Queue d} {a b : Output} (h : Rows rs a b) :
    let xs := (cells rs).flatMap pack
    b.1 = xs.reverse ++ a.1 ∧ a.2+4*xs.length ≤ b.2 ∧ b.2 ≤ a.2+6*xs.length := by
  induction h with
  | nil => simp [cells]
  | cons r x y _ ih =>
    have h₁ := x.bounds
    have h₂ := y.bounds
    simp only [cells, List.map_cons, List.flatMap_cons, ChildPacket.cells_spec,
      pack, List.length_append, List.reverse_append, List.append_assoc] at ih ⊢
    refine ⟨?_, by omega, by omega⟩
    rw [ih.1, y.output, x.output]

def store (p : Output) (rs : Queue d) := rows rs (enclose p.1 ([],p.2))

def prepare (p : Output) (rs : Queue d) : Output :=
  let a := store p rs
  WireJoin.move a.1 [] a.2

theorem stored (p : Output) (rs : Queue d) :
    let a := enclose p.1 ([],p.2)
    let z := store p rs
    let xs := word p.1 (cells rs)
    Trace ([],p.2) a ∧ Rows rs a z ∧ z.1 = xs.reverse ∧
    p.2+xs.length ≤ z.2 ∧ z.2 ≤ p.2+6*xs.length := by
  refine ⟨(chunk _).trace _, rows_ok rs _, ?_⟩
  have h := account (rows_ok rs (enclose p.1 ([],p.2)))
  simp only [store, enclose, framed, word, List.reverse_append, List.append_nil,
    List.length_append, SystemFrames.frame_length] at h ⊢
  exact ⟨h.1, by omega, by omega⟩

theorem prepared (p : Output) (rs : Queue d) :
    let xs := word p.1 (cells rs)
    let a := store p rs
    let z := prepare p rs
    z.1 = xs ∧ run BitRoutine.reverse.code a.1 (BitRoutine.reverse.fuel a.1.length) =
      some (xs,z.2-a.2) ∧ p.2+5*xs.length+3 ≤ z.2 ∧ z.2 ≤ p.2+10*xs.length+3 := by
  obtain ⟨_,_,ho,hl,hu⟩ := stored p rs
  dsimp only
  rw [WireJoin.reverse_execution]
  simp only [prepare, WireJoin.move_eq, ho, List.reverse_reverse,
    List.length_reverse, List.append_nil, List.length_nil, Option.some.injEq, Prod.mk.injEq]
  exact ⟨True.intro, ⟨True.intro, by omega⟩, by omega, by omega⟩

end FlatnessBits.PlainTape
