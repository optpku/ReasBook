/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortSource

namespace FlatnessBits.PortBound
open LiftPath BranchTape LayerCells LayerPort Binary
open ResidualStorage (record encode)
variable {k n u : ℕ} {r : Residual k} {rs : Queue k} {raw bs : Bits}

/-- Each term in the transfer cost is tied to a reader or an actual run.
The last component is determined by the first successful fuel. -/
def time (r : Residual k) (rs : Queue k) (raw : Bits) (t u v : ℕ) :=
  3 * (record r).length + 2 + (t + u) +
    (5 * raw.length + 2 * (pack rs).length + 6 + v)

theorem invoice (hr : MarkerResidual.Active r) (hu : LayerOperand.source r hr = some (raw, u))
    (hd : Delivered k raw (pack rs) bs) :
    let x := frame raw ++ pack rs
    ∃ t v, visit k (pack (r :: rs)) (legal rs hr) = some (bs, time r rs raw t u v) ∧
      t ≤ 2 * (record r).length ∧ LayerFuel.Exact (machine k).code x bs v ∧
      bs.length < v ∧ v ≤ (machine k).fuel x.length := by
  obtain ⟨t, ht, hb⟩ := PortSource.decoded hr hu
  unfold Delivered at hd
  obtain ⟨v, hv, hl, hf⟩ := IndexedCode.measured hd
  have hg : send k raw (pack rs) =
      some (bs, 5 * raw.length + 2 * (pack rs).length + 6 + v) := by
    simp only [send, joined, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have he : Cursor.payload (pack (r :: rs)) =
      some (record r, pack rs, 3 * (record r).length + 2) := by
    rw [LayerCells.cons, Cursor.same, QueueUnpack.raw]
  rw [IndexedCode.compute, IndexedCode.exact_run] at hv
  exact ⟨t, v, evaluated (LayerOperand.read k) (send k) (legal rs hr) he ht hg,
    hb, LayerFuel.precise hv, hl, hf⟩

def cap (k : ℕ) (p : Polynomial ℕ) (n : ℕ) :=
  40 * n + 5 * k + 40 + p.eval (9 * n + 2 * k + 5)

theorem small (k n : ℕ) (p : Polynomial ℕ) : 7 ≤ cap k p n := by unfold cap; omega

theorem bounded {p : Polynomial ℕ} (hp : ∀ l, p.eval l = (machine k).fuel l)
    (hr : MarkerResidual.Active r) (hu : LayerOperand.source r hr = some (raw, u))
    (hd : Delivered k raw (pack rs) bs) (hq : (encode (r :: rs)).length ≤ n)
    (hm : raw.length ≤ 3 * n + k + 2) (hc : u ≤ n) :
    ∃ t, visit k (pack (r :: rs)) (legal rs hr) = some (bs, t) ∧
      7 + t + (2 * n + 4) ≤ cap k p n := by
  obtain ⟨t, v, he, ht, _, _, hv⟩ := invoice hr hu hd
  have hs := LayerCells.bound rs
  rw [show encode (r :: rs) = record r ++ encode rs from rfl, List.length_append] at hq
  rw [← hp, List.length_append, SystemFrames.frame_length] at hv
  have hf := hv.trans (evalMono p (show _ ≤ 9 * n + 2 * k + 5 by omega))
  refine ⟨_, he, ?_⟩
  unfold cap time
  omega

end FlatnessBits.PortBound
