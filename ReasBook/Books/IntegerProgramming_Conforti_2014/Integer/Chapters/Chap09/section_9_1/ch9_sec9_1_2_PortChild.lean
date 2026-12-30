/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortBound

namespace FlatnessBits.PortChild
open BranchTape LiftPath LayerCells LayerChild LayerPort LayerInvoice
open ResidualStorage (encode)
variable {k n : ℕ} {r : Residual k} {rs zs : Queue k} {ys : Bits}
local instance : ReturnControl.Driver := LayerFeed.driver

theorem continuing {p : Polynomial ℕ} (hp : ∀ l, p.eval l = (machine k).fuel l)
    (hr : MarkerResidual.Active r) {a : Parts} (hd : Details r rs ys a)
    (htail : ys ++ encode rs = encode zs) (hq : (encode (r :: rs)).length ≤ n)
    (hz : (encode zs).length ≤ n) (hc : a.sum ≤ n) :
    ∃ t, visit k (pack (r :: rs)) (legal rs hr) = some (true :: pack zs, t) ∧
      7 + t ≤ PortBound.cap k p n := by
  obtain ⟨d, xs, vs, hx, hi, ho, hw, ht, hj, _, hb⟩ := hd
  obtain ⟨he, _, _⟩ := written r (encode rs) vs
  obtain ⟨eq, c, hm, _⟩ := LayerOutgoing.miss _ _ he hb
  rw [eq, he] at hm htail
  have ez : rows r vs ++ rs = zs := ResidualStorage.injective k (by
    rw [show encode (rows r vs ++ rs) = encode (rows r vs) ++ encode rs by
      simp [ResidualStorage.encode]]
    exact htail)
  have hl : (encode (rows r vs)).length ≤ n := by
    rw [← htail, List.length_append] at hz
    omega
  have hm' : (true :: pack (rows r vs)).length ≤ 3 * n + k + 2 := by
    have hw' := LayerCells.bound (rows r vs)
    rw [List.length_cons]
    omega
  have hu := PortSource.splitCost hr d.val hx hw ht hj
  rw [← ez]
  obtain ⟨t, hv, hf⟩ := PortBound.bounded hp hr hu (LayerPort.more rs hm) hq hm' (by
    unfold PortSource.charge
    rw [hi, ho]
    unfold Parts.sum at hc
    omega)
  exact ⟨t, hv, by omega⟩

end FlatnessBits.PortChild
