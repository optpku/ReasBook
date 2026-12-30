/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableFields

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}

open AxisPair (input)
open RowDigit (combine)
attribute [local irreducible] asSystem numerators AxisAnswer.routine

def inverseTable := (asSystem.seq convertShape).seq numerators
def pair := combine inverseTable copyBits
def answer := pair.seq AxisAnswer.routine

variable (V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)
local notation "S" => state V M a

theorem cast_inverse (hv : IsUnit V.det) : (cast V)⁻¹ = cast V⁻¹ := by
  apply Matrix.inv_eq_right_inv
  let f : ZMatrix n →+* Shape n := (Int.castRingHom ℚ).mapMatrix
  change f V * f (V⁻¹) = 1
  rw [← map_mul, Matrix.mul_nonsing_inv V hv, map_one]

theorem inverse_ok (hv : IsUnit V.det) :
    inverseTable.Emits S (entries V⁻¹) := by
  have hc := convert_ok (cast V) a (WordUnimodularInverse.regular V hv)
  rw [cast_inverse V hv] at hc
  exact chain (chain (system_ok V M a) hc) (numerators_ok V⁻¹ a)

theorem pair_ok (hv : IsUnit V.det) :
    pair.Emits S (input V⁻¹ V M a) :=
  concat (chain (inverse_ok V M a hv) (framed _)) (copy_spec _)

theorem answer_ok (hv : IsUnit V.det) :
    answer.Emits S (encodeAnswer (FromReduction.solve M a V⁻¹ V)) :=
  chain (pair_ok V M a hv) (AxisAnswer.output V⁻¹ V M a)

open Polynomial AxisCost RestoreSize
attribute [local irreducible] pair answer

theorem inverse_cost : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (U : ZMatrix d)
    (D : Shape d) (x : Fin d → ℚ), IsUnit U.det →
    ∃ t, Trace pair (state U D x) (input U⁻¹ U D x) t ∧
      (state U D x).length + t + (input U⁻¹ U D x).length ≤
        p.eval (matrixSize U + rational_linear_system_encoding_size D x) := by
  obtain ⟨f,hf⟩ := pair.polynomial
  let q : Polynomial ℕ := 16*X + 8*(X*X) + 4*X + 2 + (7*X+2)
  refine ⟨(X+f+f).comp q,?_⟩
  intro d U D x hu
  obtain ⟨t,ht,hb⟩ := exact_steps (pair_ok U D x hu)
  refine ⟨t,ht,?_⟩
  have hd : d ≤ rational_linear_system_encoding_size D x :=
    (vector_size_ge x).trans (Nat.le_add_left _ _)
  have hl : (state U D x).length ≤ q.eval
      (matrixSize U + rational_linear_system_encoding_size D x) := by
    have hs := shape_length D x
    have hn : d ≤ matrixSize U + rational_linear_system_encoding_size D x :=
      hd.trans (Nat.le_add_left _ _)
    have hh := Nat.mul_le_mul hn hn
    rw [SharpState.size]
    simp only [q,eval_add,eval_mul,eval_ofNat,eval_X]
    omega
  rw [eval_comp]
  apply le_trans _ (evalMono (X+f+f) hl)
  rw [eval_add,eval_add,eval_X,hf]
  have := ht.2.1
  omega

end FlatnessBits.IntegerTable
