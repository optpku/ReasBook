/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentDecision

namespace FlatnessBits.LayerStream
open Binary Stream Polynomial BitRoutine
variable {m n : ℕ}

def echo : Program :=
  [.pop false 3 1 2, .emit false 0, .emit true 0, .halt]

theorem copied (xs acc : Bits) :
    execute echo (2 * xs.length + 2) ⟨0,xs,[],acc⟩ =
      some (acc.reverse ++ xs, 2 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    have h := ih (b :: acc)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    rw [List.length_cons, show 2 * (xs.length + 1) + 2 = 2 * xs.length + 2 + 2 by omega]
    have hs : ProgramChain.Steps echo ⟨0,b::xs,[],acc⟩ ⟨0,xs,[],b::acc⟩ 2 := by
      cases b <;> exact ProgramChain.step rfl rfl (ProgramChain.step rfl rfl ProgramChain.stop)
    exact hs h

def suffix (f : Block) := f 0 ++ echo.map (ProgramChain.shift (f 0).length)

/-- Transform the given prefix and pass all remaining fields in one traversal. -/
theorem exact_suffix {f : Block} {x y : Bits} (h : Reads f x y) (t : Bits) :
    let c := 2 * t.length + 2 + x.length + y.length
    run (suffix f) (x ++ t) c = some (y ++ t,c) := by
  intro c
  have hc := (ProgramChain.relocated (f 0) echo ⟨0,t,[],y.reverse⟩ _).trans
    (copied t y.reverse)
  rw [List.reverse_reverse] at hc
  have he := h [] (echo.map (ProgramChain.shift (f 0).length)) t [] (y ++ t)
    (2 * t.length + 2) (2 * t.length + 2)
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at he
  simp only [ProgramChain.move, Nat.add_zero] at hc
  exact he hc

def pass (f : Block) : BitRoutine :=
  ⟨suffix f,fun k => 2 * k + 2,⟨2 * X + 2,by intro k; simp⟩⟩

theorem passed {f : Block} {x y : Bits} (h : Reads f x y) (hy : y.length ≤ x.length)
    (t : Bits) : (pass f).Emits (x ++ t) (y ++ t) := by
  refine ⟨_,run_mono (exact_suffix h t) ?_⟩
  simp only [pass, List.length_append]
  omega

def take (f : Block) : BitRoutine :=
  ⟨program f,fun k => 2 * k + 1,⟨2 * X + 1,by intro k; simp⟩⟩

theorem taken {f : Block} {x y : Bits} (h : Reads f x y) (hy : y.length ≤ x.length)
    (t : Bits) : (take f).Emits (x ++ t) y := by
  refine ⟨_,run_mono (h.exact_run t) ?_⟩
  simp only [take, List.length_append]
  omega

end FlatnessBits.LayerStream
