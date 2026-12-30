/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentControl

namespace FlatnessBits.DescentCompact
open Binary LiftPath DescentExit DescentSplice DescentJobs FieldBranch BitRoutine DescentControl
variable {m n : ℕ}

theorem after {s : Step} (hs : DescentControl.Valid n s) {child : BitRoutine}
    (hf : Implements n child) (box : BitRoutine)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    {c : WordCases.Case m} {t u : ℕ} {a : Answer (n+1)}
    (hc : RowClassification.inspect A b (system A b) = some (c,t))
    (he : CompactDescent.after CompactDescent.run A b (system A b) c t = some (a,u)) :
    (runStep s child box).Emits (system A b) (packet a) := by
  obtain ⟨_,hspec⟩ := RowClassification.detailed n
  obtain ⟨c',t',h',_,hv⟩ := hspec A b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans h'))
  refine chain (GraphJoin.concat (hs.inspect A b _ _ hc) (MatrixCommit.copy_spec _)) ?_
  cases c with
  | empty =>
    cases he
    exact selected _ _ false (selected _ _ false ⟨1,rfl⟩)
  | unbounded => cases he
  | full =>
    rw [CompactDescent.after] at he
    obtain ⟨⟨y,c,u⟩,hy,h⟩ := Option.bind_eq_some_iff.mp he
    cases h
    exact selected _ _ true (selected _ _ false (DescentExit.full A b (hs.rounding A b _ hc _ _ _ hy)))
  | fixed i =>
    rw [CompactDescent.after] at he
    obtain ⟨⟨a',t'⟩,ha,h⟩ := Option.bind_eq_some_iff.mp he
    cases h
    exact selected _ _ true (selected _ _ true
      (chain (hs.prepare A b hv.1 _ (.inl ⟨i,hv.2.2.1,rfl⟩))
        (DescentFixed.fixed hf A b i hv.1 hv.2.2.1 ha)))

def compact (s : ℕ → Step) : ℕ → BitRoutine
  | 0 => DescentExit.leaf
  | j+1 => runStep (s j) (compact s j) LayerControl.reject

theorem compiled (s : ℕ → Step) (k : ℕ) (hs : ∀ j < k, DescentControl.Valid j (s j)) :
    Implements k (compact s k) := by
  induction k with
  | zero => exact leaf_ok
  | succ j ih =>
    intro m A b a u h
    rw [CompactDescent.run, CompactDescent.advance] at h
    obtain ⟨⟨c,t⟩,he,ha⟩ := Option.bind_eq_some_iff.mp h
    exact after (hs j (Nat.lt_succ_self j)) (ih (fun i hi => hs i (by omega))) _ A b he ha

end FlatnessBits.DescentCompact
