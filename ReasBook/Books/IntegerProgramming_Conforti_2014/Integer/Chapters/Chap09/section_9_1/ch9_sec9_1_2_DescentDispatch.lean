/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentControl

namespace FlatnessBits.DescentDispatch
open Binary BitRoutine FieldBranch PathSlice
variable {k d : ℕ}

/-- All decisions here are bit instructions. Table construction depends only
on the ambient dimension and the finite family of routines. -/
def table (k : ℕ) (family : ℕ → BitRoutine) (i : ℕ) : ℕ → BitRoutine
  | 0 => branch (family (PortIndex.dim k i k)) GraphJoin.erase
  | j+1 => branch (family (PortIndex.dim k i k)) (table k family (i+1) j)

theorem row (family : ℕ → BitRoutine) {x y : Bits} (hd : d ≤ k)
    (hx : (family d).Emits x y) (i f j : ℕ) (he : i+j = count d k) (hb : j ≤ f) :
    (table k family i f).Emits (List.replicate j true ++ false :: x) y := by
  induction j generalizing i f with
  | zero =>
    simp only [Nat.add_zero] at he
    subst i
    have hh : (family (PortIndex.dim k (count d k) k)).Emits x y := by
      rw [PortIndex.inverse hd le_rfl]
      exact hx
    cases f <;> rw [table] <;> exact selected _ _ false hh
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [table,List.replicate_succ,List.cons_append]
      exact selected _ _ true (ih (i+1) f (by omega) (by omega))

def dispatch (k : ℕ) (family : ℕ → BitRoutine) :=
  (GraphJoin.together (FieldOps.drop.seq (PortSuffix.reader k)) MatrixCommit.copyBits).seq
    (table k family 0 (count 0 k))

theorem dispatched (family : ℕ → BitRoutine) (s : SystemReader.Input) (hd : s.n ≤ k)
    (x : Bits) {y : Bits} (hx : (family s.n).Emits (frame x ++ s.encode) y) :
    (dispatch k family).Emits (frame x ++ s.encode) y := by
  obtain ⟨_,_,_,h⟩ := PortSuffix.execution s hd []
  rw [List.append_nil] at h
  have hh : (PortSuffix.reader k).Emits s.encode (PortSuffix.port s.n k []) := ⟨_,h⟩
  refine chain (GraphJoin.concat (chain (FieldOps.dropped x _) hh) (MatrixCommit.copy_spec _)) ?_
  rw [PortSuffix.port,List.append_assoc,List.cons_append,List.nil_append]
  exact row family hd hx 0 _ _ (Nat.zero_add _) (FrameCursor.cap _ _)

end FlatnessBits.DescentDispatch
