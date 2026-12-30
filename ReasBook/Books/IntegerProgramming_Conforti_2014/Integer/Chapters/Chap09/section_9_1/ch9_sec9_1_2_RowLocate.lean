/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowFamily

namespace FlatnessBits.RowLocate
open Binary BitRoutine FieldOps GraphJoin FieldBranch
open RowAccess (indexed)
open DescentPacket (wrap framed)
variable {m n : ℕ}

def firstIndex := together FlagInterval.seen (FirstFlag.routine.seq (wrap false))

theorem seen (g : Fin m → Bool) :
    (List.ofFn g).any id = ((List.finRange m).find? g).isSome := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ,List.any_cons,List.finRange_succ,List.find?_cons,List.find?_map,ih]
    cases g 0 <;> simp [Function.comp_def]

theorem located (g : Fin m → Bool) :
    firstIndex.Emits (List.ofFn g) (((List.finRange m).find? g).isSome ::
      frame (RowNumbers.marks ((((List.finRange m).find? g).map Fin.val).getD m))) := by
  have hv := FlagInterval.any_spec (List.ofFn g)
  rw [seen] at hv
  exact concat hv (chain (FirstFlag.emits g) (framed _))

def choose (n : ℕ) (test fetch : BitRoutine) :=
  (together ((RowFamily.visit n test).seq firstIndex) MatrixCommit.copyBits).seq
    (branch (tag false erase) (tag true fetch))

def result (g : Fin m → Bits) : Option (Fin m) → Bits
  | none => [false]
  | some i => true :: g i

theorem chosen (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {test fetch : BitRoutine} (f : Fin m → Bool) (g : Fin m → Bits)
    (ht : ∀ i, test.Emits (indexed i.val (system A b)) [f i])
    (hg : ∀ i, f i = true → fetch.Emits (indexed i.val (system A b)) (g i)) :
    (choose n test fetch).Emits (system A b) (result g ((List.finRange m).find? f)) := by
  have h := concat (chain (RowFamily.flags A b f ht) (located f)) (MatrixCommit.copy_spec _)
  cases e : (List.finRange m).find? f with
  | none =>
    rw [e] at h
    exact chain h (selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩))
  | some i =>
    rw [e] at h
    exact chain h (selected _ _ true (tagged true (hg i (List.find?_some e))))

def firstNonzero (n : ℕ) := choose n (nonzero n) (DirectRow.routine n)

theorem first_nonzero (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (firstNonzero n).Emits (system A b)
      (result (fun i => rationals (A i)) ((List.finRange m).find? (fun i => decide (A i ≠ 0)))) :=
  chosen A b _ _ (nz_spec A b) (fun i _ => DirectRow.emits A b i)

end FlatnessBits.RowLocate
