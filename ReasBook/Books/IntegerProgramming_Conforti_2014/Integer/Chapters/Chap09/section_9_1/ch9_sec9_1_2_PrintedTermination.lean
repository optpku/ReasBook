/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedHistory
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BasisAudit

namespace FlatnessBits.PrintedTermination
open Conforti96 RationalAdjacent PrintedHistory Polynomial
attribute [local irreducible] PrintedHistory.atRound
variable {n : ℕ} (B : RationalBasis n)

theorem defined : (PrintedRun.run B).isSome := by
  obtain ⟨V,s,_,hr,_⟩ := PrintedRun.finished B
  simp [hr]

/-- Swaps plus the terminal sweep. Step zero denotes the input. -/
def index : ℕ := ((PrintedRun.run B).get (defined B)).2 + 1

theorem index_eq {V : Change n} {s : ℕ} (hr : PrintedRun.run B = some (V, s)) :
    index B = s + 1 := by
  simp [index, hr]

theorem positive : 0 < index B := Nat.succ_pos _

theorem bounded : index B ≤ PrintedRun.limit B := by
  obtain ⟨V,s,_,hr,hl,_⟩ := PrintedRun.finished B
  rw [index_eq B hr]
  exact hl

theorem iterations : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d),
    index M ≤ p.eval M.encodingSize := by
  refine ⟨3 * (((X + (X + 4 * X)) * X) * X + 1),?_⟩
  intro d M
  apply (bounded M).trans
  have hd := PrintedLength.dimension M
  simp only [eval_mul, eval_add, eval_ofNat, eval_X, eval_one, PrintedRun.limit]
  gcongr

theorem output {V : Change n} {s : ℕ} (hr : PrintedRun.run B = some (V, s))
    {t : ℕ} (ht : index B ≤ t) : matrixAt B t = V := by
  rw [index_eq B hr] at ht
  cases t with
  | zero => omega
  | succ t => exact (first_stop B (PrintedRun.limit B) 1 hr).2.2 t (by omega)

theorem terminal : PrintedRun.run B =
    some (matrixAt B (index B), index B - 1) := by
  obtain ⟨V,s,_,hr,_⟩ := PrintedRun.finished B
  rw [output B hr le_rfl, index_eq B hr, Nat.add_sub_cancel]
  exact hr

theorem stable_iff (t : ℕ) (ht : 0 < t) :
    Stable (basisAt B t) ↔ index B ≤ t := by
  obtain ⟨V,s,_,hr,_⟩ := PrintedRun.finished B
  obtain ⟨hp,he,_⟩ := first_stop B (PrintedRun.limit B) 1 hr
  rw [basisAt, ← RationalAdjacent.stable]
  constructor
  · intro h
    rw [index_eq B hr]
    cases t with
    | zero => omega
    | succ t =>
      by_contra hh
      exact he t (by omega) h
  · intro h
    rw [output B hr h]
    exact hp

theorem reduced :
    FlatnessTransference.PrintedReduced (basisAt B (index B)) :=
  ⟨sized B _ (positive B), (stable_iff B _ (positive B)).mpr le_rfl⟩

theorem constant_after {t : ℕ} (ht : index B ≤ t) :
    basisAt B t = basisAt B (index B) := by
  have h := output B (terminal B) ht
  have aux (U V : Change n) (hu : IsUnit U.det) (hv : IsUnit V.det) (e : U = V) :
      B.basisAfterUnimodular U hu = B.basisAfterUnimodular V hv := by
    subst V
    rfl
  exact aux (matrixAt B t) (matrixAt B (index B)) (valid B t) (valid B (index B)) h

theorem stronger_iff (t : ℕ) (ht : 0 < t) :
    LegacyReduction.Reduced (basisAt B t) ↔
      index B ≤ t ∧ BasisConditions.accepted B (matrixAt B (index B)) = true := by
  rw [BasisConditions.accepted_iff B _ (valid B (index B))]
  change LegacyReduction.Reduced (basisAt B t) ↔ index B ≤ t ∧ LegacyReduction.Reduced (basisAt B (index B))
  constructor
  · intro h
    have hl := (stable_iff B t ht).mp (old_implies_printed h.2)
    exact ⟨hl,by rwa [← constant_after B hl]⟩
  · rintro ⟨hl,h⟩
    rwa [constant_after B hl]

end FlatnessBits.PrintedTermination
