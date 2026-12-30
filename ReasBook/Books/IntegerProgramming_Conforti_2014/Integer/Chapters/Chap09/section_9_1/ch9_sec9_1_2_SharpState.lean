/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpAnswer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapStop

namespace FlatnessBits.SharpState
open Binary BitRoutine FieldOps Columns VertexTuples
open OperandBundle (fork paired)
open RestoreSize (matrixSize)
variable {n : ℕ} {s : Bits}

def entries (U : ZMatrix n) := blocks (fun i => blocks (integer ∘ U i))
def state (U : ZMatrix n) (C : Shape n) (a : Fin n → ℚ) := frame (entries U) ++ system C a
def save (u : CutMatrix.Code n) := VertexFields.write (fun i => VertexFields.write (u i))
def load (n : ℕ) : CutMatrix.Code n := fun i j =>
  peek.seq ((RowCombine.atField i).seq (RowCombine.atField j))
def shape (n : ℕ) : VertexDeterminant.Table n :=
  Matrix.of fun i j => drop.seq (GaugeCheck.matrix i j)
def center (i : Fin n) := drop.seq (GaugeCheck.center i)
def start (n : ℕ) :=
  fork (save (fun i j => RowArithmetic.constInt ((1 : ZMatrix n) i j))) MatrixCommit.copyBits

theorem saved {u : CutMatrix.Code n} {U : ZMatrix n} (hu : CutMatrix.Produces u s U) :
    (save u).Emits s (entries U) :=
  VertexFields.written _ _ (fun i => VertexFields.written _ _ (hu i))

variable (U : ZMatrix n) (C : Shape n) (a : Fin n → ℚ)

theorem loaded : CutMatrix.Produces (load n) (state U C a) U :=
  fun i j => chain (peeked _ _) (chain (lookup (fun k => blocks (integer ∘ U k)) i)
    (lookup (integer ∘ U i) j))

theorem read : VertexDeterminant.Reads (shape n) (state U C a) C :=
  fun i j => chain (dropped _ _) (chain (AttachWord.emits _ _) (RowAccess.cell_spec C a i j))

theorem centered (i : Fin n) : (center i).Emits (state U C a) (rational (a i)) :=
  chain (dropped _ _) (GaugeCheck.centered C a i)

theorem started : (start n).Emits (system C a) (state 1 C a) :=
  paired (saved (fun _ _ => RowArithmetic.constant _ _)) (MatrixCommit.copy_spec _)

theorem size : (state U C a).length =
    16 * matrixSize U + 4 * (n * n) + 2 * n + 1 + (system C a).length := by
  have h := MatrixWrite.length U
  simp only [MatrixWrite.enc,vector,flat_length] at h
  simp only [state, List.length_append, SystemFrames.frame_length, entries, blocks,
    flat_length, Function.comp_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end FlatnessBits.SharpState
