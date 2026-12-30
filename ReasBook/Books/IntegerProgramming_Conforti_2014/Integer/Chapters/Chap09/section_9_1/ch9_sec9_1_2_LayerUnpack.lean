/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSplit

namespace FlatnessBits.LayerUnpack
open Binary BitRoutine LayerColumns BranchSearch
variable {m n : ℕ}
open LayerBatch (Record)
open FieldBranch

def plain (r : Record n) := integer r.1 ++ vector r.2.1 ++ r.2.2

def pair (r : Record n) : PortBatch.Pair := (vector r.2.1,r.2.2)

def Good (rs : List (Record n)) :=
  ∀ r ∈ rs, ∃ s : SystemReader.Input, s.n ≤ n ∧ r.2.2 = s.encode

def inspect := GraphJoin.together PortBatch.test MatrixCommit.copyBits

theorem inspected (xs : Bits) : inspect.Emits xs ((!xs.isEmpty) :: xs) :=
  GraphJoin.concat (PortBatch.tested xs) (MatrixCommit.copy_spec xs)

theorem present (r : Record n) (rs : List (Record n)) :
    (!(plain r ++ rs.flatMap plain).isEmpty) = true := rfl

def loop (n : ℕ) : ℕ → BitRoutine
  | 0 => PortBatch.closed
  | i + 1 => inspect.seq (branch GraphJoin.erase ((LayerSplit.record n).seq (loop n i).tail.tail))

theorem empty (n i : ℕ) : (loop n i).Emits [] [] := by
  cases i with
  | zero => exact PortBatch.close
  | succ i =>
    rw [loop]
    exact chain (inspected []) (selected _ _ false ⟨1,rfl⟩)

theorem decoded (rs : List (Record n)) (h : Good rs) (i : ℕ) (hi : rs.length ≤ i) :
    (loop n i).Emits (rs.flatMap plain) (PortBatch.pack (rs.map pair)) := by
  induction rs generalizing i with
  | nil => exact empty n i
  | cons r rs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      obtain ⟨s,hn,he⟩ := h r List.mem_cons_self
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem r hy)) i (Nat.le_of_succ_le_succ hi)
      rw [loop,List.flatMap_cons,List.map_cons,pair,PortBatch.pack]
      refine chain (inspected _) ?_
      rw [present,plain,he]
      exact selected _ _ true (chain (LayerSplit.decoded r.1 r.2.1 s hn _) (second _ (second _ ht)))

theorem actual (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (js : List ℤ) : Good (LayerBatch.expected c A b js) := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨⟨m,n,c.childA A,c.childb A b j⟩,le_rfl,rfl⟩

end FlatnessBits.LayerUnpack
