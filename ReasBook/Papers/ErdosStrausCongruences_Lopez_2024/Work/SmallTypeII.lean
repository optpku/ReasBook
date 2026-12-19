/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeIIEgyptian
import Mathlib.Tactic.IntervalCases

namespace ESExperiment

/-- The reduced Type II equation confines x to an interval depending only on n. -/
theorem typeII_reduced_x_bounds {n x r s : Nat} (hx : 0 < x) (hr : 0 < r) (hs : 0 < s)
    (he : (4 * x) * (r * s) = n * (r * s) + x * (r + s)) : n<4 * x ∧ 2 * x≤n := by
  have hrs : 0 < r*s := Nat.mul_pos hr hs
  have hsum0 := Nat.add_sub_one_le_mul (by omega : r ≠ 0) (by omega : s ≠ 0)
  have hsum : r+s≤2*(r*s) := by omega
  have hterm : x*(r+s)≤2*(x*(r*s)) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left x hsum
  have he' : 4*(x*(r*s))=n*(r*s)+x*(r+s) := by simpa [Nat.mul_assoc] using he
  have hb : (2*x)*(r*s)≤n*(r*s) := by
    have : 2*(x*(r*s))≤n*(r*s) := by omega
    simpa [Nat.mul_assoc] using this
  have hxu : 2*x≤n := Nat.le_of_mul_le_mul_right hb hrs
  have hpos : 0 < x*(r+s) := Nat.mul_pos hx (by omega)
  have hxl : n<4*x := Nat.lt_of_mul_lt_mul_right (by omega : n*(r*s)<(4*x)*(r*s))
  exact ⟨hxl,hxu⟩

private theorem no_typeII_equation_twentyFive_ordered {x r s : Nat}
    (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) (hg : Nat.gcd 25 x = 1)
    (he : (4 * x) * (r * s) = 25 * (r * s) + x * (r + s)) (hrs : r≤s) : False := by
  obtain ⟨hxl,hxu⟩ := typeII_reduced_x_bounds hx hr hs he
  have hx7 : 7≤x := by omega
  have hx12 : x≤12 := by omega
  have hw : (4*x-25)+25=4*x := by omega
  have heW : (4*x-25)*(r*s)=x*(r+s) := by
    have he' : ((4*x-25)+25)*(r*s)=25*(r*s)+x*(r+s) := by rw [hw]; exact he
    rw [Nat.add_mul] at he'
    omega
  have hle : x*(r+s)≤(2*x)*s := by
    have hsum : r+s≤2*s := by omega
    have ht := Nat.mul_le_mul_left x hsum
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht
  have hmul : ((4*x-25)*r)*s≤(2*x)*s := by
    calc
      ((4*x-25)*r)*s = (4*x-25)*(r*s) := by ring
      _ = x*(r+s) := heW
      _ ≤ (2*x)*s := hle
  have hbound : (4*x-25)*r≤2*x := Nat.le_of_mul_le_mul_right hmul hs
  have hr4 : r≤4 := by
    interval_cases x <;> norm_num at hbound <;> omega
  interval_cases x <;> interval_cases r <;> norm_num [Nat.gcd] at hg <;> norm_num at he <;> omega

/-- A complete obstruction for the exact square example used in the paper. -/
theorem not_hasTypeII_twentyFive : ¬ HasTypeII 25 := by
  intro h
  obtain ⟨x,r,s,hx,hr,hs,hg,he⟩ :=
    (TypeIIEgyptianBridge.hasTypeII_iff_equation (by decide : 0 < (25:Nat))).mp h
  by_cases hrs : r≤s
  · exact no_typeII_equation_twentyFive_ordered hx hr hs hg he hrs
  · have hsr : s≤r := by omega
    apply no_typeII_equation_twentyFive_ordered hx hs hr hg _ hsr
    simpa [Nat.mul_comm,Nat.add_comm] using he

end ESExperiment
