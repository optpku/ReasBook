/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathCoordinate

/-! Exercise 9.10, equation (9.9). A single bit program consumes the raw
path and terminal point. The program is compiled for the two dimensions,
independently of every entry, bit width and input length. -/
namespace FlatnessBits.PathMachine
open Binary Polynomial PathCoordinate
open SharedMarkers (output)
open MarkerStart (entries)
open ReplayWords (input)
variable {k n : ℕ}

def gather (k n : ℕ) : List (Fin n) → BitRoutine
  | [] => GraphJoin.erase
  | i::is => GraphJoin.together ((coord k n i).seq SignedRow.signed) (gather k n is)

theorem gathered (p : LiftPath.Path k n) (z : Fin k → ℤ) (w : ℕ)
    (hw : ∀ i, EncodingSize.integer (p.apply z i) ≤ w) (is : List (Fin n)) :
    (gather k n is).Emits (output w (entries p z)) ((is.map (p.apply z)).flatMap integer) := by
  induction is with
  | nil => exact ⟨1,rfl⟩
  | cons i is ih =>
    rw [gather,List.map_cons,List.flatMap_cons]
    exact GraphJoin.concat (BitRoutine.chain (execution p z w i)
      (SignedRow.signed_spec w _ (hw i))) ih

def front (n : ℕ) : BitRoutine :=
  ⟨MarkerStart.program n.factorial,
    fun l ↦ 7*n.factorial*l^2+(13+3*n.factorial)*l+6,
    MarkerStart.budget n.factorial,fun l ↦ by simp [MarkerStart.budget]⟩

theorem prepared (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (front n).Emits (input p z) (output (n.factorial*(input p z).length) (entries p z)) := by
  apply BitRoutine.from_solver (p:=MarkerStart.solver n.factorial) rfl
    (by intro l;simp [front,MarkerStart.solver,MarkerStart.budget])
  exact ⟨_,run_mono (MarkerStart.path_run p z).1 (MarkerStart.path_run p z).2⟩

def routine (k n : ℕ) := (front n).seq (gather k n (List.finRange n))

theorem emits (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (routine k n).Emits (input p z) (vector (p.apply z)) := by
  have hf := ReplaySpace.fits p z
  rw [RestoreSize.vector_bits,ReplaySpace.width] at hf
  have h := gathered p z (n.factorial*(input p z).length) (fun i ↦ by
    have := RestoreSize.entry_size (p.apply z) i
    omega) (List.finRange n)
  rw [← List.ofFn_eq_map] at h
  exact BitRoutine.chain (prepared p z) h

theorem solver (k n : ℕ) :
    ∃ s : Solver, s.code = (routine k n).code ∧
      ∀ (p : LiftPath.Path k n) (z : Fin k → ℤ), s.Produces (input p z) (vector (p.apply z)) := by
  obtain ⟨q,hq⟩ := (routine k n).polynomial
  exact ⟨⟨_,q⟩,rfl,fun p z ↦ BitRoutine.to_solver q hq (emits p z)⟩

def allowance (routines : ℕ → BitRoutine) : ℕ → ℕ → ℕ
  | 0,l => (routines 0).fuel l
  | m+1,l => allowance routines m l + (routines (m+1)).fuel l

theorem bounded (routines : ℕ → BitRoutine) (m : ℕ) :
    ∃ q : Polynomial ℕ, (∀ l, q.eval l = allowance routines m l) ∧
      ∀ k ≤ m, ∀ l, (routines k).fuel l ≤ allowance routines m l := by
  induction m with
  | zero =>
    obtain ⟨q,hq⟩ := (routines 0).polynomial
    refine ⟨q,hq,fun k hk l ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact le_rfl
  | succ m ih =>
    obtain ⟨q,hq,hb⟩ := ih
    obtain ⟨r,hr⟩ := (routines (m+1)).polynomial
    refine ⟨q+r,fun l ↦ by rw [eval_add,hq,hr,allowance],fun k hk l ↦ ?_⟩
    rw [allowance]
    rcases Nat.eq_or_lt_of_le hk with h|h
    · subst k; exact Nat.le_add_left _ _
    · exact le_trans (hb k (Nat.le_of_lt_succ h) l) (Nat.le_add_right _ _)

theorem uniform (routines : ℕ → BitRoutine) (m : ℕ) :
    ∃ q : Polynomial ℕ, ∀ k ≤ m, ∀ l, (routines k).fuel l ≤ q.eval l := by
  obtain ⟨q,hq,hb⟩ := bounded routines m
  exact ⟨q,fun k hk l ↦ by rw [hq];exact hb k hk l⟩

/-- The evaluator receives bits, without the decoded path or a proof of validity. -/
def evaluate (k n : ℕ) := IndexedCode.compute (routine k n)

theorem certified (n : ℕ) :
    ∃ q : Polynomial ℕ, ∀ {k} (p : LiftPath.Path k n) (z : Fin k → ℤ),
      ∃ t, evaluate k n (input p z) = some (vector (p.apply z),t) ∧
        run (routine k n).code (input p z) (q.eval (input p z).length) =
          some (vector (p.apply z),t) ∧
        (vector (p.apply z)).length < t ∧ t ≤ q.eval (input p z).length := by
  obtain ⟨q,hq⟩ := uniform (fun d ↦ routine d n) n
  refine ⟨q,fun {k} p z ↦ ?_⟩
  obtain ⟨t,hr,lo,hi⟩ := BitRoutine.measured (emits p z)
  have hb := hq k p.dimension (input p z).length
  refine ⟨t,?_,run_mono hr hb,lo,le_trans hi hb⟩
  rw [evaluate,IndexedCode.compute,IndexedCode.exact_run]
  exact hr

end FlatnessBits.PathMachine
