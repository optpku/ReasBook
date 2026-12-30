/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelExtract

namespace EllipsoidCut.Grid.ShapePanel
variable {ι : Type*} {L d s H : ι → ℕ}

lemma bound_rate (p : Polynomial ℕ) (n : Rate L d) (w : Rate L s) (h : Rate L H) :
    Rate L (fun i => bound p (d i) (s i) (H i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have c := Rate.const L 3
  have f := Rate.const L 4
  have g := Rate.const L 8
  have j := Rate.const L 15
  have u := (n.mul (n.mul w)).add (n.mul b)
  have l := (u.mul (u.mul (u.add c))).add u
  have v := l.add (((l.add c).mul (l.mul (l.add a))).add (l.add c))
  have y : Rate L (fun i => invBits (d i) (s i)) := (b.mul ((v.mul l).add a)).add c
  have t := (b.mul ((n.mul w).add (n.mul y))).add c
  have k := (b.mul ((((f.mul ((t.add c).add b)).add j).add t).add b)).add c
  have m := (f.mul ((y.add ((b.mul (y.add k)).add c)).add b)).add j
  have z := g.mul (n.add a)
  have tab := n.mul (n.mul ((m.cap.add m).add z))
  have loop := (f.mul ((n.add a).pow 2)).add (n.mul (tab.add (b.mul (n.add a))))
  have r := (b.mul ((t.add ((Rate.const L 100).mul ((t.add f).add a))).add b)).add c
  have cost := n.mul (n.mul (((loop.add r.cap).add r).add z))
  have size := n.mul (n.mul r)
  have test := (b.mul size).add (g.mul ((n.add a).pow 3))
  have time := size.eval p
  have q := w.add time
  have scan := ((f.mul (n.mul q)).add (g.mul ((n.add a).pow 2))).add (Reduce.rate n q h)
  exact ((cost.add test).add time).add ((n.mul scan).add a)

end EllipsoidCut.Grid.ShapePanel
