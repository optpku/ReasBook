/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Separator
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Callback

namespace Subtour723
open EncodingSize EllipsoidCut.Grid
variable {n m : ℕ}

/-- Adapt the actual separator to the callback interface for the ellipsoid
method. No table of proper subsets is constructed. -/
def code (E : Edges n m) : Callback.Code m where
  run := separate E
  written := fun q _ _ => written E q

private theorem rate {ι : Type*} (n m l : ι → ℕ) :
    Rate (fun i => graphBits (n i) (m i) + l i) (fun i => budget (n i) (m i) (l i)) := by
  let s := fun i => graphBits (n i) (m i) + l i
  have hn : Rate s n := Rate.small (by intro i; unfold s graphBits; omega)
  have hm : Rate s m := Rate.small (by intro i; unfold s graphBits; omega)
  have hl : Rate s l := Rate.small (fun _ => Nat.le_add_left _ _)
  have ht : Rate s s := Rate.small (fun _ => le_rfl)
  have one := Rate.const s 1
  have two := Rate.const s 2
  have three := Rate.const s 3
  have four := Rate.const s 4
  have hw := (hn.add hm).add two
  have hs := (hm.add one).mul (((Rate.const s 64).mul hw).mul hw)
  have hd := (hm.mul four).add hl
  have hv := (two.mul hd).add three
  have hc := ((((hs.add hs).add hd.bits).add hd.bits).add (hv.add hv).bits)
  have hstep := hs.add (hs.add (hn.mul hc))
  have hr := (hs.add (hs.add (hn.mul hstep))).add hc
  have hu := (hl.add (hm.mul four)).add four
  have hrow := ((hu.bits.add (hu.add ((two.mul hu).add three)).bits).add one).add (one.add hu)
  have hf := (hs.add (hs.add (hn.mul hr))).add (one.add hrow)
  have count := ((hm.add hm).add hn).add hn
  have setupRate := ht.add ((count.add one).mul hs)
  exact (setupRate.add (one.add (count.mul hrow))).add hf

theorem uniform_budget :
    ∃ π : Polynomial ℕ, ∀ n m l, budget n m l ≤ π.eval (graphBits n m + l) := by
  obtain ⟨π,hπ⟩ := rate (ι:=ℕ × ℕ × ℕ) Prod.fst (fun i => i.2.1) (fun i => i.2.2)
  exact ⟨π,fun n m l => hπ (n,m,l)⟩

/-- One polynomial for all sizes, input graphs and rational queries. -/
theorem uniform :
    ∃ π : Polynomial ℕ, ∀ {n m : ℕ} (E : Edges n m) (q : Fin m → ℚ),
      FixedQuery.Separates (poly E) q ((code E).run q).1 ∧
      ((code E).run q).2 ≤ π.eval (graphBits n m + rationalVector q) := by
  obtain ⟨π,hπ⟩ := uniform_budget
  exact ⟨π, fun E q => ⟨(separate_spec E q).1,(separate_spec E q).2.trans (hπ _ _ _)⟩⟩

end Subtour723
