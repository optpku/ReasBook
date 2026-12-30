/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ConditionGap

namespace FlatnessBits.PrintedHistory
open Conforti96 RationalAdjacent RationalSweep PrintedRun
variable {n : ℕ} (B : RationalBasis n)

/-- Input state for the indexed round of the existing printed loop.
After termination, queries use the input to its final sweep. -/
def atRound (U : Change n) : ℕ → Change n
  | 0 => U
  | t + 1 =>
    match pick B (sweep B U n) with
    | none => U
    | some i => atRound (interchange (sweep B U n) i) t

def tested (U : Change n) (t : ℕ) := sweep B (atRound B U t) n

theorem unit (U : Change n) (hu : IsUnit U.det) (t : ℕ) :
    IsUnit (atRound B U t).det := by
  induction t generalizing U with
  | zero => exact hu
  | succ t ih =>
    rw [atRound]
    split
    · exact hu
    · rename_i i hi
      exact ih _ (PrintedRun.step B U hu i hi).progress.1

theorem first_stop (m : ℕ) (U : Change n) {V : Change n} {s : ℕ}
    (h : PrintedRun.loop B m U = some (V, s)) :
    pick B V = none ∧ (∀ t < s, pick B (tested B U t) ≠ none) ∧
      ∀ t ≥ s, tested B U t = V := by
  induction m generalizing U s with
  | zero => simp [PrintedRun.loop] at h
  | succ m ih =>
    rw [PrintedRun.loop] at h
    cases hp : pick B (sweep B U n) with
    | none =>
      have he : (sweep B U n, 0) = (V, s) := by simpa [hp] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      refine ⟨hp,by simp,?_⟩
      intro t _
      cases t <;> simp [tested,atRound,hp]
    | some i =>
      let W := interchange (sweep B U n) i
      cases hr : PrintedRun.loop B m W with
      | none =>
        unfold W at hr
        simp [hp,hr] at h
      | some pair =>
        obtain ⟨T,r⟩ := pair
        have he : (T,r+1) = (V,s) := by
          unfold W at hr
          simpa [hp,hr] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he.symm
        obtain ⟨hd,hlt,hge⟩ := ih W hr
        refine ⟨hd,?_,?_⟩
        · intro t ht
          cases t with
          | zero => simp [tested,atRound,hp]
          | succ t =>
            simp only [tested,atRound,hp]
            exact hlt t (by omega)
        · intro t ht
          cases t with
          | zero => omega
          | succ t =>
            simp only [tested,atRound,hp]
            exact hge t (by omega)

def matrixAt : ℕ → Change n
  | 0 => 1
  | t + 1 => tested B 1 t

theorem valid (t : ℕ) : IsUnit (matrixAt B t).det := by
  cases t with
  | zero => simp [matrixAt]
  | succ t =>
    obtain ⟨hv,_⟩ := complete B _ (unit B 1 (by simp) t)
    exact hv

noncomputable def basisAt (t : ℕ) := B.basisAfterUnimodular (matrixAt B t) (valid B t)

theorem starts : basisAt B 0 = B.basis := ConditionGap.unit_change B _

theorem preserves (t : ℕ) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range (basisAt B t)) :=
  B.basisAfterUnimodular_span _ _

theorem sized (t : ℕ) (ht : 0 < t) : basis_reduction_condition_i (basisAt B t) := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨_,_,hs⟩ := complete B _ (unit B 1 (by simp) t)
    exact hs

end FlatnessBits.PrintedHistory
