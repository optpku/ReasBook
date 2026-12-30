/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassStrongCheck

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

open PrintedHistory PrintedTermination
open BasisConditions (accepted)
open Stream (data)
attribute [local irreducible] basisProgram verifyState appendZeros beginTable index matrixAt

def verifyBasis (q : Polynomial ℕ) := (appendZeros.seq beginTable).seq (verifyState q)

theorem verify_ok {q : Polynomial ℕ} (hq : Rows.Fits q) (B : RationalBasis n) :
    (verifyBasis q).Emits (data B.basisMatrix) [accepted B 1] :=
  chain (chain (append_ok _) (begin_ok _ _)) (state_check B 1 0 hq)

attribute [local irreducible] verifyBasis

theorem verify_output {q : Polynomial ℕ} (hq : Rows.Fits q) (B : RationalBasis n) :
    (verifyBasis q).Emits (PrintedContract.tape B) [accepted B (matrixAt B (index B))] := by
  rw [← BasisCheck.agreement B _ (valid B (index B))]
  exact verify_ok hq (BasisCheck.result B _ (valid B (index B)))

theorem check_trace : ∃ q f : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    ∃ b t, (b = true ↔ LegacyReduction.Reduced B.basis) ∧
    Trace (verifyBasis q) (data B.basisMatrix) [b] t ∧ t ≤ f.eval B.encodingSize := by
  obtain ⟨q,hq⟩ := Rows.fits
  obtain ⟨f,hf⟩ := (verifyBasis q).polynomial
  refine ⟨q,f.comp (14*X+5),?_⟩
  intro d B
  obtain ⟨t,ht,hb⟩ := exact_steps (verify_ok hq B)
  refine ⟨_,t,BasisCheck.specification B,ht,hb.trans ?_⟩
  rw [← hf,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_ofNat]
  exact evalMono f (data_bound B)

theorem end_to_end : ∃ r s p q v f : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    ∃ (b : Bool) (t u : ℕ),
      Trace (basisProgram r s p q) (data B.basisMatrix) (PrintedContract.tape B) t ∧
      Trace (verifyBasis v) (PrintedContract.tape B) [b] u ∧
      (∀ j, 0 < j → (LegacyReduction.Reduced (basisAt B j) ↔ index B ≤ j ∧ b = true)) ∧
      FlatnessTransference.PrintedReduced (basisAt B (index B)) ∧
      t + u ≤ f.eval B.encodingSize := by
  obtain ⟨r,s,p,q,_,g,hg⟩ := printed_trace
  obtain ⟨v,hv⟩ := Rows.fits
  obtain ⟨w,hw⟩ := (verifyBasis v).polynomial
  refine ⟨r,s,p,q,v,g+w.comp g,?_⟩
  intro d B
  obtain ⟨_,_,_,_,_,hr,t,ht,hb⟩ := hg B
  obtain ⟨u,hu,hk⟩ := exact_steps (verify_output hv B)
  refine ⟨_,t,u,ht,hu,stronger_iff B,hr,?_⟩
  rw [eval_add,eval_comp]
  rw [← hw] at hk
  exact Nat.add_le_add (by omega) (hk.trans (evalMono w (by omega)))

end FlatnessBits.IntegerTable.Passes
