/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableCoefficient

namespace FlatnessBits.IntegerTable.Rows
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open Conforti96.RationalOrthogonal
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


open Polynomial AxisCost Conforti96
attribute [local irreducible] applyShear

theorem query_size (V : ZMatrix n) (D : Shape n) (x : Fin n → ℚ) (j k : Fin n) :
    (query k.val j.val (state V D x)).length ≤ 3 * (state V D x).length := by
  have hj : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
  have hk : k.val.size ≤ k.val := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [query,List.length_append,natural_length,SharpState.size]
  omega

/-- Cost of a single textbook update, including reading both indices and all
coefficients from the input. The size argument is the current state. -/
theorem shear_trace : ∃ q p : Polynomial ℕ, Fits q ∧ ∀ {d : ℕ}
    (B : RationalBasis d) (V : ZMatrix d) (a : Fin d → ℚ) (j k : Fin d),
    let s := state V B.basisMatrix a
    let w := query k.val j.val s
    let y := state (RationalSweep.shear B V j k) B.basisMatrix a
    ∃ t, Trace (applyShear q) w y t ∧ w.length + t + y.length ≤ p.eval s.length := by
  obtain ⟨q,hq⟩ := fits
  obtain ⟨p,hp⟩ := (applyShear q).polynomial
  refine ⟨q,(X+p+p).comp (3*X),hq,?_⟩
  intro d B V a j k s w y
  obtain ⟨t,ht,hb⟩ := exact_steps (shear_ok B V a hq j k)
  refine ⟨t,ht,?_⟩
  rw [eval_comp,eval_mul,eval_ofNat,eval_X]
  apply le_trans _ (evalMono (X+p+p) (query_size V B.basisMatrix a j k))
  rw [eval_add,eval_add,eval_X,hp]
  exact Nat.add_le_add (Nat.add_le_add le_rfl hb) (ht.2.1.le.trans hb)

end FlatnessBits.IntegerTable.Rows
