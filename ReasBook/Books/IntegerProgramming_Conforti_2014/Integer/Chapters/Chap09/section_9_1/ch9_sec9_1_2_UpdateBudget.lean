/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateWrite

namespace FlatnessBits.UpdateCode
open scoped Matrix
open Binary BitRoutine FieldOps FieldOffset AxisFold
open GraphJoin (concat together)
open AxisProduct (packet rowCount rowDim skip rows columns)
open VertexQuotient (literal constantQ divide divided)
open GaugeProduct (product times minus difference)
open TrialTransport (plus added)
open Central (State rate ceilingRoot)
open QueueCount (marks)
attribute [local irreducible] AxisFold.dot AxisFold.total GaugeProduct.product GaugeProduct.difference
  VertexQuotient.divide TrialTransport.plus SharpChoice.choose

open AxisCost Polynomial UpdateSize ReducedSize FlatnessSupport
attribute [local irreducible] program

def packetCap {R : Type} [CommSemiring R] (x : R) :=
  let z := x * (x * (2 * x + 1)) + x * (2 * x + 1)
  11 * (z + z) + 7

theorem local_size {ι : Type} {k l : ℕ} (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ)
    (hk : k ≤ l) (hs : Fits S l) (hd : ∀ i, height (d i) ≤ l) :
    (data e S d).length ≤ packetCap l := by
  have hz (x : ℚ) (hx : height x ≤ l) : EncodingSize.rational x ≤ 2 * l + 1 :=
    (to_length x).trans (by omega)
  have hm := Precision.matrix_bound (mat e S) (fun i j => hz _ (hs.1 (e i) (e j)))
  have hc := Precision.vector_bound (S.2 ∘ e) (fun i => hz _ (hs.2 (e i)))
  have hn := Precision.vector_bound (d ∘ e) (fun i => hz _ (hd (e i)))
  apply (BallCut.length (mat e S) (S.2 ∘ e) (mat e S) (d ∘ e)).trans
  simp only [packetCap, AxisInner.size, rational_linear_system_encoding_size]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply (Nat.add_le_add (Nat.add_le_add hm hc) (Nat.add_le_add hm hn)).trans
  gcongr

theorem measured : ∃ p : Polynomial ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {k l : ℕ} (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ), k ≤ l → Fits S l →
    (∀ i, height (d i) ≤ l) → ∃ t, Trace program (data e S d) (output e S d) t ∧
      (data e S d).length + t ≤ p.eval l := by
  obtain ⟨a,ha⟩ := program.polynomial
  refine ⟨(X + a).comp (packetCap X),?_⟩
  intro ι _ _ k l e S d hk hs hd
  obtain ⟨t,ht,hb⟩ := exact_steps (program_ok e S d)
  refine ⟨t,ht,?_⟩
  have he : (packetCap (X : Polynomial ℕ)).eval l = packetCap l := by
    simp only [packetCap, eval_mul, eval_add, eval_one, eval_X, eval_ofNat]
  rw [eval_comp, he]
  apply le_trans _ (evalMono (X + a) (local_size e S d hk hs hd))
  rw [eval_add, eval_X, ha]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.UpdateCode
