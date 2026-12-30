/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTablePrice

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


open SweepUniform SweepWidth

def Prefix (B : RationalBasis n) (V : Change n) (b : ℕ) : Prop :=
  (∀ m ≤ n, matrixSize (sweep B V m) ≤ b) ∧
  (∀ j : Fin n, Ready B V j → ∀ m ≤ j.val, matrixSize (column B V j m) ≤ b)

theorem prefix_bound : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d) (V : Change d),
    IsUnit V.det → Prefix B V (p.eval (B.encodingSize + matrixSize V)) := by
  obtain ⟨p,hp⟩ := SingleUniform.shear_bound
  let u : Polynomial ℕ := X * (X * (X + X*X*(p+X*X+4)))
  refine ⟨u,?_⟩
  intro d B V hv
  let s := B.encodingSize + matrixSize V
  have hn : d ≤ s := (PrintedLength.dimension B).trans (Nat.le_add_right _ _)
  have hc : Control B V (p.eval s) s 0 := by
    simp only [Control,Nat.add_zero,Nat.zero_mul]
    exact ⟨fun j k _ => magnitude _ ((Nat.le_add_left _ _).trans (hp B V j k)),
      fun i j => ((entry_size (V i) j).trans (row_size V i)).trans (Nat.le_add_left _ _)⟩
  have hmax : maximumSize d (p.eval s) s ≤ u.eval s := by
    simp only [maximumSize,u,eval_mul,eval_add,eval_X,eval_ofNat]
    gcongr
  have hz : Charges B (p.eval s) s (p.eval (s + u.eval s)) := by
    intro U hU j k
    have he := (hp B U j k).trans (evalMono p (show B.encodingSize + matrixSize U ≤
      s + u.eval s from Nat.add_le_add (Nat.le_add_right _ _) (hU.trans hmax)))
    omega
  constructor
  · intro m hm
    exact (matrix (sweep_run hv hc hz m hm).1 (Nat.mul_le_mul_right _ hm)).trans hmax
  · intro j hr m hm
    have h : 0 + m ≤ d*d := by
      have h1 : 1 ≤ d := by omega
      simpa using Nat.mul_le_mul (show m ≤ d by omega) h1
    exact (matrix (column_run hv j hr hc hz m hm h).1 h).trans hmax

end FlatnessBits.IntegerTable.Passes
