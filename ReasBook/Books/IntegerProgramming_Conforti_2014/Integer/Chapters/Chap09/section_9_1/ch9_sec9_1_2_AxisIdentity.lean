/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisMatrix

/-! Verify the initial matrix used by SharpState directly on the system
tape. Both traversals take their size from that tape. -/
namespace FlatnessBits.AxisIdentity
open Binary BitRoutine Polynomial Columns FieldOps
open AxisVisit (visit visited)
open QueueCount (marks)
open RowFamily (record)
open VertexTuples (blocks)
variable {n : ℕ}

def equal : BitRoutine :=
  ⟨InputEquality.code,fun l => 5 * l + 5,⟨5 * X + 5,by intro l; simp⟩⟩

theorem equal_ok (i j : Fin n) :
    equal.Emits (frame (marks i.val) ++ marks j.val) [decide (i = j)] := by
  have hh := FrameReverse.compare_spec (marks i.val) (marks j.val)
  have he : marks i.val = marks j.val ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (by simpa [marks] using congrArg List.length h)
    · rintro rfl
      rfl
  rw [show (marks i.val).reverse = marks i.val by simp [marks],decide_eq_decide.mpr he] at hh
  exact from_solver (a:=equal) (p:=FrameReverse.compareSolver) rfl
    (by intro l; simp [equal,FrameReverse.compareSolver]) hh

def literal (z : ℤ) : BitRoutine :=
  ⟨Stream.program (Stream.write (integer z)),fun _ => 1 + (integer z).length,
    ⟨C (1 + (integer z).length),fun _ => eval_C⟩⟩

theorem literal_ok (z : ℤ) : (literal z).Emits [] (integer z) :=
  ⟨_,(Stream.writes (integer z)).exact_run []⟩

def entry := (head true drop).seq (equal.seq (FieldBranch.branch (literal 0) (literal 1)))

theorem entry_ok (x : Bits) (i j : Fin n) :
    entry.Emits (record (record x i) j) (integer ((1 : ZMatrix n) i j)) := by
  have he := first true (marks j.val) (dropped x (marks i.val))
  refine chain he (chain (equal_ok i j) ?_)
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · rw [if_pos hij,decide_eq_true hij]
    exact FieldBranch.selected _ _ true (literal_ok 1)
  · rw [if_neg hij,decide_eq_false hij]
    exact FieldBranch.selected _ _ false (literal_ok 0)

def row := visit true peek entry
def matrix := visit true MatrixCommit.copyBits row
def start := duplicate.seq (head true (InputAxis.height.seq matrix))

theorem row_ok (i : Fin n) :
    row.Emits (record (marks n) i) (blocks (integer ∘ (1 : ZMatrix n) i)) := by
  rw [blocks,List.ofFn_eq_map,List.flatMap_map]
  exact visited true (peeked (marks n) (marks i.val))
    (integer ∘ (1 : ZMatrix n) i) (entry_ok _ i)

theorem matrix_ok (d : ℕ) : matrix.Emits (marks d) (SharpState.entries (1 : ZMatrix d)) := by
  rw [SharpState.entries,blocks,List.ofFn_eq_map,List.flatMap_map]
  exact visited true (MatrixCommit.copy_spec (marks d))
    (fun i => blocks (integer ∘ (1 : ZMatrix d) i)) row_ok

theorem started (M : Shape n) (a : Fin n → ℚ) :
    start.Emits (system M a) (SharpState.state 1 M a) :=
  chain (dup _) (first true _ (chain (InputAxis.rows M a) (matrix_ok n)))

end FlatnessBits.AxisIdentity
