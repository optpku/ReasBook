/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentCompact

namespace FlatnessBits.DescentRoot
open Binary LiftPath DescentExit DescentSplice DescentJobs FieldBranch BitRoutine DescentControl
variable {m n : ℕ}
open DescentCompact

def root (s : ℕ → Step) : ℕ → BitRoutine
  | 0 => DescentExit.leaf
  | j+1 => runStep (s j) (compact s j) ((BoxProgram.routine (j+1)).seq (compact s (j+1)))

theorem global_ok (s : ℕ → Step) (hs : ∀ j < n, DescentControl.Valid j (s j))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {a : Answer n} {u : ℕ}
    (h : GlobalDescent.run A b (system A b) = some (a,u)) :
    (root s n).Emits (system A b) (packet a) := by
  cases n with
  | zero => exact leaf_ok A b a u h
  | succ j =>
    rw [GlobalDescent.run,GlobalDescent.positive] at h
    obtain ⟨⟨c,t⟩,he,ha⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at ha
    have hv := hs j (Nat.lt_succ_self j)
    by_cases hu : c = .unbounded
    · subst c
      rw [if_pos rfl] at ha
      obtain ⟨_,_,z,_,_,hz,_⟩ := GlobalDescent.boxed_trace A b ha
      rw [root,runStep]
      refine chain (GraphJoin.concat (hv.inspect A b _ _ he) (MatrixCommit.copy_spec _)) ?_
      exact selected _ _ false (selected _ _ true
        (chain (BoxProgram.emits A b) (compiled s (j+1) hs _ _ a z hz)))
    · rw [if_neg hu] at ha
      exact after hv (compiled s j (fun i hi => hs i (by omega))) _ A b he ha

def first (s : ℕ → Step) (k : ℕ) := (root s k).seq DescentPacket.finish

theorem initial (s : ℕ → Step) (k : ℕ) (hs : ∀ j < k, DescentControl.Valid j (s j)) :
    LayerAssemble.Initial k (first s k) := by
  intro l A b a u h
  obtain ⟨_,spec⟩ := GlobalDescent.certified k
  obtain ⟨a',t,ht,_⟩ := spec A b
  obtain ⟨_,hx,_⟩ := StackDescent.initial_same k A b _ ht
  obtain ⟨_,hw,_⟩ := SwapDescent.initial_same k A b _ hx
  obtain ⟨_,hd,_⟩ := DirectInitial.transfer A b hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans h))
  exact chain (global_ok s hs A b ht) (DescentPacket.packed _)

end FlatnessBits.DescentRoot
