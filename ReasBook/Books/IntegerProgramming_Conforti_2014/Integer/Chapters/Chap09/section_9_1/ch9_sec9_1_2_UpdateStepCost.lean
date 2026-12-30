/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateNext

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
attribute [local irreducible] writeState

theorem step_cost : ∃ p : Polynomial ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {k l : ℕ} (e : Fin k ≃ ι) (S : State ι) (d : ι → ℚ) (b : ℕ),
    k + Rounded.places (Fintype.card ι) b ≤ l → Fits S l →
    (∀ i, height (d i) ≤ l) →
    let s := source (data e S d) (Rounded.places (Fintype.card ι) b)
    ∃ t, Trace writeState s (encode e (Rounded.step b S d)) t ∧ s.length + t ≤ p.eval l := by
  obtain ⟨a,ha⟩ := writeState.polynomial
  refine ⟨(X + a).comp (2 * packetCap X + 1 + X),?_⟩
  intro ι _ _ k l e S d b hk hs hd s
  obtain ⟨t,ht,hb⟩ := exact_steps (next_ok e S d b)
  refine ⟨t,ht,?_⟩
  have he : (2 * packetCap (X : Polynomial ℕ) + 1 + X).eval l = 2 * packetCap l + 1 + l := by
    simp only [packetCap, eval_mul, eval_add, eval_one, eval_X, eval_ofNat]
  have hlen : s.length ≤ 2 * packetCap l + 1 + l := by
    have := local_size e S d (show k ≤ l by omega) hs hd
    unfold s
    rw [source, List.length_append, SystemFrames.frame_length,
      List.length_replicate]
    omega
  rw [eval_comp, he]
  apply le_trans _ (evalMono (X + a) hlen)
  rw [eval_add, eval_X, ha]
  exact Nat.add_le_add le_rfl hb

end FlatnessBits.UpdateCode
