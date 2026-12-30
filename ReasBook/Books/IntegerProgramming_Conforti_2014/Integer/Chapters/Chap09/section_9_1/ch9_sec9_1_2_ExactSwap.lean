/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IndexedCode

namespace FlatnessBits.SwapRows
open Conforti96 PrintedRun MatrixWrite

theorem threshold {p : Program} {s : Config} {y : Bits} {f t : ℕ}
    (h : execute p f s = some (y,t)) (k : ℕ) :
    execute p k s = if t ≤ k then some (y,t) else none := by
  induction f generalizing s t k with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      cases hu : advance s i with
      | none =>
        simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,hu,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        cases k <;> simp [execute,hi,hu]
      | some u =>
        simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,hu] at h
        obtain ⟨⟨z,r⟩,hr,e⟩ := Option.bind_eq_some_iff.mp h
        cases e
        cases k with
        | zero => simp [execute]
        | succ k =>
          rw [execute]
          simp only [hi,Option.bind_eq_bind,Option.bind_some,hu,ih hr k]
          split <;> simp_all only [Option.bind_some, Option.bind_none, Option.pure_def,
            Nat.succ_le_succ_iff, if_true, if_false]

theorem exact_indexed {n : ℕ} (V : Change n) (i : Fin (n-1)) (tail : Bits) (k : ℕ) :
    IndexedCode.evalCode (code (n := n) i) (enc V ++ tail) k =
      if charge V i ≤ k then some (enc (interchange V i),charge V i) else none := by
  rw [IndexedCode.exact_run]
  exact threshold (p := code (n := n) i) (s := {left := enc V ++ tail})
    (f := charge V i) (execution V i tail) k

end FlatnessBits.SwapRows

namespace FlatnessBits.SwapRows
open Conforti96 PrintedRun MatrixWrite
theorem bounded_indexed {n : ℕ} (V : Change n) (i : Fin (n-1)) (tail : Bits) :
    IndexedCode.evalCode (code (n := n) i) (enc V ++ tail) (1+6*(enc V).length+n) =
      some (enc (interchange V i),charge V i) := by
  rw [exact_indexed,if_pos (charge_bound V i)]
end FlatnessBits.SwapRows
