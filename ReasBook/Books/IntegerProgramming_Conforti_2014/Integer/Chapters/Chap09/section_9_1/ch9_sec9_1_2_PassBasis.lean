/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassMeasured

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}


open Stream (data)
open PrintedHistory PrintedTermination
attribute [local irreducible] transition outputBasis generate index matrixAt

def basisProgram (r s p q : Polynomial ℕ) :=
  outputBasis (generate r s (transition p q))

theorem written {r s p q : Polynomial ℕ} (hr : fits r s) (hp : Enough p) (hq : Rows.Fits q)
    (B : RationalBasis n) :
    (basisProgram r s p q).Emits (data B.basisMatrix) (PrintedContract.tape B) :=
  output_ok B.basisMatrix (matrixAt B (index B))
    (generated B 0 r s _ hr (history B 0 hp hq))

theorem data_bound (B : RationalBasis n) : (data B.basisMatrix).length ≤ 14 * B.encodingSize + 5 := by
  have h := Conforti96.Small.charge_bound B
  unfold Conforti96.Small.charge at h
  omega

attribute [local irreducible] basisProgram
/-- One bit program for the squared-norm condition printed in the textbook.
This does not identify the printed condition with the stronger interface. -/
theorem printed_trace : ∃ r s p q a f : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    0 < index B ∧ index B ≤ a.eval B.encodingSize ∧
    PrintedRun.run B = some (matrixAt B (index B), index B - 1) ∧
    (∀ t, (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (basisAt B t))) ∧
    (∀ t, 0 < t → basis_reduction_condition_i (basisAt B t)) ∧
    FlatnessTransference.PrintedReduced (basisAt B (index B)) ∧
    ∃ t, Trace (basisProgram r s p q) (data B.basisMatrix) (PrintedContract.tape B) t ∧
      (data B.basisMatrix).length + t + (PrintedContract.tape B).length ≤
        f.eval B.encodingSize := by
  obtain ⟨r,s,hr⟩ := sizes
  obtain ⟨p,hp⟩ := enough
  obtain ⟨q,hq⟩ := Rows.fits
  obtain ⟨a,ha⟩ := iterations
  obtain ⟨f,hf⟩ := (basisProgram r s p q).polynomial
  refine ⟨r,s,p,q,a,(X+f+f).comp (14*X+5),?_⟩
  intro d B
  obtain ⟨t,ht,hb⟩ := exact_steps (written hr hp hq B)
  refine ⟨positive B,ha B,terminal B,preserves B,sized B,PrintedTermination.reduced B,t,ht,?_⟩
  have he (l : ℕ) : (14*X+5 : Polynomial ℕ).eval l = 14*l+5 := by simp
  rw [eval_comp,he]
  apply le_trans _ (evalMono (X+f+f) (data_bound B))
  rw [eval_add,eval_add,eval_X,hf]
  exact Nat.add_le_add (Nat.add_le_add le_rfl hb) (ht.2.1.le.trans hb)

end FlatnessBits.IntegerTable.Passes
