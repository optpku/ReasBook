/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProgramChain

/-! An emitted bit is inserted below the tagged right stack. Move each
pair across temporarily and then restore it. Both traversals are counted. -/
namespace FlatnessBits.ProgramChain
variable {p : Program} (q : Program) {j k : ℕ} {b : Bool}

theorem insert (h : p[j]? = some (.emit b k)) (l r w : Bits) :
    Steps (chain p q) (state (base j+1) l (pack r w))
      (state (base j+8) l (pack r (b::w))) (8*r.length+3) := by
  have f := fetch q h
  induction r generalizing l with
  | nil =>
    refine step (f 1 (by decide)) rfl ?_
    refine step (f 6 (by decide)) rfl ?_
    exact step (f 7 (by decide)) rfl stop
  | cons a r ih =>
    rw [List.length_cons,show 8*(r.length+1)+3 = 8*r.length+3+4+4 by omega]
    refine step (f 1 (by decide)) rfl ?_
    cases a
    · refine step (f 2 (by decide)) rfl ?_
      refine step (f 3 (by decide)) rfl ?_
      refine step (f 5 (by decide)) rfl ?_
      refine join (n := 8*r.length+3) (k := 4) (ih (true::false::l)) ?_
      refine step (f 8 (by decide)) rfl ?_
      refine step (f 9 (by decide)) rfl ?_
      refine step (f 10 (by decide)) rfl ?_
      exact step (f 12 (by decide)) rfl stop
    · refine step (f 2 (by decide)) rfl ?_
      refine step (f 4 (by decide)) rfl ?_
      refine step (f 5 (by decide)) rfl ?_
      refine join (n := 8*r.length+3) (k := 4) (ih (true::true::l)) ?_
      refine step (f 8 (by decide)) rfl ?_
      refine step (f 9 (by decide)) rfl ?_
      refine step (f 11 (by decide)) rfl ?_
      exact step (f 12 (by decide)) rfl stop

theorem emit (h : p[j]? = some (.emit b k)) (l r w : Bits) :
    Steps (chain p q) (state (base j) l (pack r w))
      (state (base k) l (pack r (b::w))) (8*r.length+5) := by
  refine step (fetch q h 0 (by decide)) rfl ?_
  refine join (n := 8*r.length+3) (k := 1) (insert q h (false::l) r w) ?_
  exact step (fetch q h 8 (by decide)) rfl stop

theorem cleanup (h : p[j]? = some .halt) (l r : Bits) :
    Steps (chain p q) (state (base j) l r)
      (state (base j+1) [] r) (l.length+1) := by
  induction l with
  | nil => exact step (fetch q h 0 (by decide)) rfl stop
  | cons a l ih => cases a <;> exact step (fetch q h 0 (by decide)) rfl ih

theorem discard (h : p[j]? = some .halt) (r w : Bits) :
    Steps (chain p q) (state (base j+1) [] (pack r w))
      (state (base j+3) [] w) (2*r.length+1) := by
  induction r with
  | nil => exact step (fetch q h 1 (by decide)) rfl stop
  | cons a r ih =>
    rw [List.length_cons,show 2*(r.length+1)+1 = 2*r.length+1+2 by omega]
    refine step (fetch q h 1 (by decide)) rfl ?_
    cases a <;> exact step (fetch q h 2 (by decide)) rfl ih

theorem reverse (h : p[j]? = some .halt) (w l : Bits) :
    Steps (chain p q) (state (base j+3) l w)
      (state (base p.length) (w.reverse ++ l) []) (2*w.length+1) := by
  induction w generalizing l with
  | nil => exact step (fetch q h 3 (by decide)) rfl stop
  | cons a w ih =>
    rw [List.length_cons,show 2*(w.length+1)+1 = 2*w.length+1+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases a
    · refine step (fetch q h 3 (by decide)) rfl ?_
      exact step (fetch q h 4 (by decide)) rfl (ih _)
    · refine step (fetch q h 3 (by decide)) rfl ?_
      exact step (fetch q h 5 (by decide)) rfl (ih _)

theorem finish (h : p[j]? = some .halt) (l r w : Bits) :
    Steps (chain p q) (state (base j) l (pack r w))
      (state (base p.length) w.reverse []) (l.length+2*r.length+2*w.length+3) := by
  have hx := join (join (cleanup q h l (pack r w)) (discard q h r w)) (reverse q h w [])
  rw [List.append_nil] at hx
  convert hx using 1
  omega

end FlatnessBits.ProgramChain
