/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectHeader

namespace FlatnessBits.MarkerEllipsoid
open Columns Conforti96 Polynomial FlatnessGeometry SwapEllipsoid

def onTape (k : ℕ) (mode : Bool) (xs : Bits) (hx : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) := do
  let (s,t) := DirectHeader.systemInput k xs hx
  if h : s.n = s.m then
    let D : Shape s.m := h ▸ s.A
    let (y,u) ← if mode then image D s.b else displacement D s.b
    return (y,t+u)
  else none

theorem read_back {d : ℕ} (D : Shape d) (b : Fin d → ℚ) (h : MarkerHeader.Encoded d (system D b)) :
    DirectHeader.systemInput d (system D b) h = (⟨d,d,D,b⟩,MarkerHeader.cost ⟨d,d,D,b⟩) :=
  DirectHeader.decoded ⟨d,d,D,b⟩ d le_rfl

theorem from_canonical (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ)
    (mode : Bool), IsUnit D.det → ∃ (c : FromReduction.Cert (region D b mode)) (t : ℕ),
      onTape d mode (system D b) ⟨⟨d,d,D,b⟩,rfl,le_rfl⟩ = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (system D b).length := by
  obtain ⟨q,hq⟩ := displacement_spec d
  obtain ⟨r,hr⟩ := image_spec d
  refine ⟨(15*X)+(q+r),?_⟩
  intro D b mode hd
  have hs := (size_bounds D b).1
  have h := MarkerLimit.input ⟨d,d,D,b⟩
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]
  cases mode with
  | false =>
    obtain ⟨c,t,ht,hl,hb⟩ := hq D b hd
    refine ⟨c,MarkerHeader.cost ⟨d,d,D,b⟩+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono q hs)).trans (Nat.le_add_right _ _))⟩
    rw [onTape,read_back]
    simp only [Bool.false_eq_true,if_false]
    rw [ht]
    rfl
  | true =>
    obtain ⟨c,t,ht,hl,hb⟩ := hr D b hd
    refine ⟨c,MarkerHeader.cost ⟨d,d,D,b⟩+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono r hs)).trans (Nat.le_add_left _ _))⟩
    rw [onTape,read_back]
    simp only [if_true]
    rw [ht]
    rfl


end FlatnessBits.MarkerEllipsoid
