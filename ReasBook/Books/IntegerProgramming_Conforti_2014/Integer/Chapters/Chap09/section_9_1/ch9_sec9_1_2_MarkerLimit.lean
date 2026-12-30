/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerHeader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualStorage

namespace FlatnessBits.MarkerLimit
open FieldReader SystemReader LiftPath ResidualStorage

theorem margin (q : ℚ) : cost q.num q.den + 18 ≤ 15*(rational q).length := by
  have hd := Nat.size_pos.mpr q.den_pos
  rw [exact_cost,rational,integer,List.length_append,List.length_cons,natural_length,natural_length]
  omega

theorem rows {m : ℕ} (b : Fin m → ℚ) :
    rowCost b + 18*m ≤ 15*(rationals b).length := by
  induction m with
  | zero => simp [rowCost]
  | succ m ih =>
    have h := ih (Fin.init b)
    have q := margin (b (Fin.last m))
    rw [MarkerRows.split_rhs,List.length_append,MarkerRows.row_charge]
    omega

theorem input (s : Input) : MarkerHeader.cost s ≤ 15*s.encode.length := by
  have ha := FieldSystem.grid_bound (fun i ↦ s.A i)
  have hb := rows s.b
  have hm := (MarkerHeader.expand_spec s.m le_rfl).2
  simp only [MarkerHeader.cost,FieldSystem.ticks,MarkerHeader.overhead,Input.encode,
    system,List.length_append,natural_length]
  omega

end FlatnessBits.MarkerLimit
