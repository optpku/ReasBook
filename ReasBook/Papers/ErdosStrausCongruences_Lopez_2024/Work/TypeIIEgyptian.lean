/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ESExperiment
namespace TypeIIEgyptianBridge

/-- Equation obtained from an actual Type II solution by writing y=n*r,z=n*s. -/
def TypeIIEquation (n : Nat) : Prop :=
  ∃ x r s : Nat, 0 < x ∧ 0 < r ∧ 0 < s ∧ Nat.gcd n x = 1 ∧
    (4*x)*(r*s)=n*(r*s)+x*(r+s)

def Egyptian2Equation (a b : Nat) : Prop :=
  ∃ r s : Nat, 0 < r ∧ 0 < s ∧ a*(r*s)=b*(r+s)

/-- The arithmetic check is linked here to the original actual solution and
its gcd conditions; it is not used as an unverified replacement definition. -/
theorem hasTypeII_iff_equation {n : Nat} (hn : 0 < n) :
    HasTypeII n ↔ TypeIIEquation n := by
  constructor
  · rintro ⟨x,y,z,hsol,hgy,hgz,hgx⟩
    obtain ⟨hn',hx,hy,hz,he⟩ := hsol
    have hny : n ∣ y := Nat.gcd_eq_left_iff_dvd.mp hgy
    have hnz : n ∣ z := Nat.gcd_eq_left_iff_dvd.mp hgz
    obtain ⟨r,hr⟩ := hny
    obtain ⟨s,hs⟩ := hnz
    have hrp : 0 < r := by
      by_contra hzero
      have : r=0 := by omega
      rw [this,Nat.mul_zero] at hr
      omega
    have hsp : 0 < s := by
      by_contra hzero
      have : s=0 := by omega
      rw [this,Nat.mul_zero] at hs
      omega
    have hmul : (n*n)*((4*x)*(r*s)) = (n*n)*(n*(r*s)+x*(r+s)) := by
      calc
        (n*n)*((4*x)*(r*s)) = 4*x*(n*r)*(n*s) := by ring
        _ = n*((n*r)*(n*s)+x*(n*s)+x*(n*r)) := by rw [← hr,← hs]; exact he
        _ = (n*n)*(n*(r*s)+x*(r+s)) := by ring
    exact ⟨x,r,s,hx,hrp,hsp,hgx,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn) hmul⟩
  · rintro ⟨x,r,s,hx,hr,hs,hg,he⟩
    refine ⟨x,n*r,n*s,?_,by simp,by simp,hg⟩
    refine ⟨hn,hx,Nat.mul_pos hn hr,Nat.mul_pos hn hs,?_⟩
    calc
      4*x*(n*r)*(n*s) = (n*n)*((4*x)*(r*s)) := by ring
      _ = (n*n)*(n*(r*s)+x*(r+s)) := by rw [he]
      _ = n*((n*r)*(n*s)+x*(n*s)+x*(n*r)) := by ring

/-- The elementary d=x-k substitution used in the source Corollary 4. -/
theorem equation_iff_coprime_egyptian2 (k : Nat) :
    TypeIIEquation (4*k+1) ↔ ∃ d : Nat, 0 < d ∧
      Nat.gcd (4*k+1) (k+d)=1 ∧ Egyptian2Equation (4*d-1) (k+d) := by
  constructor
  · rintro ⟨x,r,s,hx,hr,hs,hg,he⟩
    have hpos : 0 < x*(r+s) := Nat.mul_pos hx (by omega)
    have hlt : (4*k+1)*(r*s)<(4*x)*(r*s) := by omega
    have hnx : 4*k+1<4*x := Nat.lt_of_mul_lt_mul_right hlt
    let d := x-k
    have hd : 0 < d := by dsimp [d]; omega
    have hxd : k+d=x := by dsimp [d]; omega
    have hdec : 4*x=(4*k+1)+(4*d-1) := by omega
    refine ⟨d,hd,by simpa [hxd] using hg,r,s,hr,hs,?_⟩
    rw [hdec,Nat.add_mul] at he
    have hh := Nat.add_left_cancel he
    simpa [hxd] using hh
  · rintro ⟨d,hd,hg,r,s,hr,hs,he⟩
    have hx : 0 < k+d := by omega
    have hdec : 4*(k+d)=(4*k+1)+(4*d-1) := by omega
    refine ⟨k+d,r,s,hx,hr,hs,hg,?_⟩
    rw [hdec,Nat.add_mul,he]

/-- Clearing precisely the positive two-term unit-fraction denominators. -/
theorem egyptian2_fraction_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Egyptian2 ((a:ℚ)/b) ↔ Egyptian2Equation a b := by
  have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  constructor
  · rintro ⟨_,r,s,hr,hs,hfrac⟩
    have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
    have hs0 : (s:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
    have he : (a:ℚ)*(r*s)=(b:ℚ)*(r+s) := by
      calc
        (a:ℚ)*(r*s) = ((a:ℚ)/b)*(b*r*s) := by field_simp [hb0,hr0,hs0]
        _ = (1/(r:ℚ)+1/(s:ℚ))*(b*r*s) := by rw [hfrac]
        _ = (b:ℚ)*(r+s) := by field_simp [hb0,hr0,hs0]; ring
    refine ⟨r,s,hr,hs,?_⟩
    exact_mod_cast he
  · rintro ⟨r,s,hr,hs,he⟩
    have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
    have hs0 : (s:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
    have heq : (a:ℚ)*(r*s)=(b:ℚ)*(r+s) := by exact_mod_cast he
    refine ⟨div_pos (by exact_mod_cast ha) (by exact_mod_cast hb),r,s,hr,hs,?_⟩
    calc
      (a:ℚ)/b = ((a:ℚ)*(r*s))/(b*r*s) := by field_simp [hb0,hr0,hs0]
      _ = ((b:ℚ)*(r+s))/(b*r*s) := by rw [heq]
      _ = 1/(r:ℚ)+1/(s:ℚ) := by field_simp [hb0,hr0,hs0]; ring

end TypeIIEgyptianBridge

/-- The full source-facing statement, with the essential gcd condition made
explicit, and linked to actual positive rational unit-fraction solutions. -/
theorem hasTypeII_iff_coprime_egyptian2 (k : Nat) :
    HasTypeII (4*k+1) ↔ ∃ d : Nat, 0 < d ∧
      Nat.gcd (4*k+1) (k+d)=1 ∧ Egyptian2 (((4*d-1:Nat):ℚ)/(k+d)) := by
  rw [TypeIIEgyptianBridge.hasTypeII_iff_equation (by omega),
    TypeIIEgyptianBridge.equation_iff_coprime_egyptian2]
  constructor
  · rintro ⟨d,hd,hg,he⟩
    refine ⟨d,hd,hg,?_⟩
    simpa only [Nat.cast_add] using
      (TypeIIEgyptianBridge.egyptian2_fraction_iff (a:=4*d-1) (b:=k+d) (by omega) (by omega)).mpr he
  · rintro ⟨d,hd,hg,he⟩
    refine ⟨d,hd,hg,?_⟩
    apply (TypeIIEgyptianBridge.egyptian2_fraction_iff (a:=4*d-1) (b:=k+d) (by omega) (by omega)).mp
    simpa only [Nat.cast_add] using he

/-- No Type II solution exists for 6. The proof bounds the reduced x to 2 or
3, both excluded by the actual gcd condition. -/
theorem not_hasTypeII_six : ¬ HasTypeII 6 := by
  intro h
  obtain ⟨x,r,s,hx,hr,hs,hg,he⟩ :=
    (TypeIIEgyptianBridge.hasTypeII_iff_equation (by decide : 0 < (6:Nat))).mp h
  have hrs : 0 < r*s := Nat.mul_pos hr hs
  have hsum0 := Nat.add_sub_one_le_mul (by omega : r ≠ 0) (by omega : s ≠ 0)
  have hsum : r+s ≤ 2*(r*s) := by omega
  have hterm : x*(r+s) ≤ 2*(x*(r*s)) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left x hsum
  have he' : 4*(x*(r*s))=6*(r*s)+x*(r+s) := by simpa [Nat.mul_assoc] using he
  have hb : (2*x)*(r*s) ≤ 6*(r*s) := by
    have : 2*(x*(r*s)) ≤ 6*(r*s) := by omega
    simpa [Nat.mul_assoc] using this
  have hxu : 2*x ≤ 6 := Nat.le_of_mul_le_mul_right hb hrs
  have hpos : 0 < x*(r+s) := Nat.mul_pos hx (by omega)
  have hxl : 6<4*x := Nat.lt_of_mul_lt_mul_right (by omega : 6*(r*s)<(4*x)*(r*s))
  have hcases : x=2 ∨ x=3 := by omega
  rcases hcases with rfl | rfl
  · exact (by decide : Nat.gcd 6 2 ≠ 1) hg
  · exact (by decide : Nat.gcd 6 3 ≠ 1) hg

end ESExperiment
