/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowSingleton

namespace FlatnessBits.RowLabels
open Binary BitRoutine FieldBranch GraphJoin RowSingleton
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)
open WordCases (Case)
variable {m n : ℕ} {q d : BitRoutine}

def read (n : ℕ) (q d : BitRoutine) :=
  RowLocate.choose n (row n q) ((DirectRow.routine n).seq d)

def classify (n : ℕ) (q d : BitRoutine) :=
  (together (RowSingleton.check n q) copyBits).seq
    (branch (tag false (tag false erase)) (tag true (read n q d)))

def label (A : Matrix (Fin m) (Fin n) ℚ) (f : (Fin n → ℚ) → Bits) : Case m → Bits
  | .empty => [false,false]
  | .unbounded => [false,true]
  | .full => [true,false]
  | .fixed i => true :: true :: f (A i)

theorem physical (hq : Tests (n+1) q) (f : (Fin (n+1) → ℚ) → Bits)
    (hd : ∀ v, v ≠ 0 → d.Emits (rationals v) (f v))
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (c : Case m) (t : ℕ) (ht : RowClassification.inspect A b (system A b) = some (c,t)) :
    (classify (n+1) q d).Emits (system A b) (label A f c) := by
  obtain ⟨_,hs⟩ := SystemShape.certified (n+1)
  obtain ⟨kind,k,hk,_,hv⟩ := hs A b
  cases kind with
  | unbounded => exact False.elim (hv.2 hc.isBounded)
  | empty =>
    simp only [RowClassification.inspect,hk,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ht
    rw [← ht.1]
    exact chain (concat (RowSingleton.empty hq A b hv) (copy_spec _))
      (selected _ _ false (tagged false (tagged false (a := erase) ⟨1,rfl⟩)))
  | compact =>
    obtain ⟨_,hs⟩ := RoutedRows.scan_spec n
    obtain ⟨_,hu,_⟩ := hs A b hc hv.2
    simp only [RowClassification.inspect,hk,hu,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ht
    have e := (WordRows.execution A b).symm.trans (WordRows.scan_spec A b hc hv.2)
    have hh : (read (n+1) q d).Emits (system A b)
        (RowLocate.result (fun i => f (A i)) ((List.finRange m).find? (WordRows.flag A b))) := by
      refine RowLocate.chosen A b _ _ (marked hq A b) ?_
      intro i hi
      have hn := ((WordFixed.flag_iff (A i) _).mp hi).1
      exact chain (DirectRow.emits A b i) (hd _ hn)
    rw [(Prod.mk.inj (Option.some.inj e)).1] at hh
    rw [← ht.1]
    have he := concat (RowSingleton.nonempty hq A b hv.2) (copy_spec _)
    cases hj : BranchSearch.scan A b <;> rw [hj] at hh <;>
      exact chain he (selected _ _ true (tagged true hh))

def Clears (n : ℕ) (d : BitRoutine) :=
  ∀ v : Fin n → ℚ, v ≠ 0 → d.Emits (rationals v) (vector (common_denominator_scaled_vector v))

theorem inspected (hq : Tests (n+1) q) (hd : Clears (n+1) d) :
    StageControl.Inspects n (classify (n+1) q (d.seq (wrap false))) := by
  intro m A b hc c t h
  have he := physical hq (fun v => frame (vector (common_denominator_scaled_vector v)))
    (fun v hv => chain (hd v hv) (framed _)) A b hc c t h
  cases c <;> exact he

end FlatnessBits.RowLabels
