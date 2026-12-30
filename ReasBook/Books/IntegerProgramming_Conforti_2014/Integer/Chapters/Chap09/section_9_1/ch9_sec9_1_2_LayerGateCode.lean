/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerProbe

namespace FlatnessBits.LayerGateCode
open ProgramChain BranchTape LiftPath LayerCells
variable {k : ℕ}

def preamble : Program :=
  [.pop false 3 1 2, .push false false 5, .push false true 5, .emit true 4, .halt]

def guard (a : BitRoutine) : BitRoutine where
  code := preamble ++ a.code.map (shift preamble.length)
  fuel := fun n ↦ a.fuel n + 3
  polynomial := by
    obtain ⟨p, h⟩ := a.polynomial
    exact ⟨p + 3, fun n ↦ by simp [h]⟩

theorem exhausted (a : BitRoutine) :
    LayerFuel.Exact (guard a).code [] [true] 3 :=
  LayerFuel.precise (f := 3) rfl

theorem empty (a : BitRoutine) : (guard a).Emits [] [true] := by
  refine ⟨3, ?_⟩
  exact run_mono (LayerFuel.run_at (exhausted a)) (Nat.le_add_left _ _)

theorem entered {a : BitRoutine} {x y : Bits} {f t : ℕ} (hx : x ≠ [])
    (h : run a.code x f = some (y, t)) :
    run (guard a).code x (f + 2) = some (y, t + 2) := by
  obtain ⟨b, xs, rfl⟩ := List.exists_cons_of_ne_nil hx
  have step2 : Steps (guard a).code ⟨0, b :: xs, [], []⟩ ⟨5, b :: xs, [], []⟩ 2 := by
    cases b
    · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .push false false 5) rfl rfl stop)
    · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .push false true 5) rfl rfl stop)
  unfold run at h
  rw [← relocated preamble] at h
  exact step2 h

theorem nonempty {a : BitRoutine} {r : Residual k} {rs : Queue k} {out : Bits}
    (he : a.Emits (pack (r :: rs)) out) :
    (guard a).Emits (pack (r :: rs)) out := by
  have hn : pack (r :: rs) ≠ [] := by
    intro h
    have e := congrArg List.length h
    rw [length, List.length_cons, List.length_nil] at e
    omega
  obtain ⟨t, ht⟩ := he
  exact ⟨_, run_mono (entered hn ht) (Nat.le_succ _)⟩

end FlatnessBits.LayerGateCode
