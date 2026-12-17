/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeCConstruction
import ErdosStrausCongruences_Lopez_2024.Work.PrimeClassification

namespace ESExperiment

/-- Every positive prime value of the displayed R polynomial has the actual
Type II triple constructed here. The proof avoids an external parametrization. -/
theorem inR_implies_hasTypeII_prime {p : ℕ} (hp : p.Prime) (h : InR p) :
    HasTypeII p := by
  obtain ⟨x,y,t,z,he⟩ := h
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hx : 0 < x := by
    by_contra h
    have hz : x=0 := by omega
    subst x
    simp [R] at he
    omega
  have hy : 0 < y := by
    by_contra h
    have hz : y=0 := by omega
    subst y
    simp [R] at he
    omega
  have hz : 0 < z := by
    by_contra h
    have hz : z=0 := by omega
    subst z
    simp [R] at he
    have hnonneg : (0:ℤ) ≤ 4*(x:ℤ)^2*y := by positivity
    nlinarith
  let W := 3+4*t
  have hW : 0 < W := by dsimp [W]; omega
  have hWz : 0 < (W:ℤ) := by exact_mod_cast hW
  have hez : (p:ℤ) = 4*(x:ℤ)*y*((z:ℤ)*W-x)-W := by
    rw [he]
    dsimp [R,W]
    push_cast
    ring
  have hzxz : (x:ℤ) < (z:ℤ)*W := by
    by_contra h
    have hdiff : (z:ℤ)*W-x ≤ 0 := by omega
    have hprod : (0:ℤ) ≤ 4*(x:ℤ)*y := by positivity
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hprod hdiff
    nlinarith
  have hzx : x < z*W := by exact_mod_cast hzxz
  let c := z*W-x
  have hc : 0 < c := by dsimp [c]; omega
  have hs : c+x = z*W := by dsimp [c]; omega
  have hcz : (c:ℤ)+(x:ℤ) = (z:ℤ)*W := by exact_mod_cast hs
  have hcz' : (c:ℤ) = (z:ℤ)*W-x := by omega
  have heqz : (4:ℤ)*x*y*c = p+W := by
    rw [hcz']
    nlinarith [hez]
  have heq : 4*x*y*c = p+W := by exact_mod_cast heqz
  have hsol := general_R_witness_solution hp.pos hx hy hz hc heq hs
  have hKpos : 0 < x*y*c := by positivity
  have hWle : W ≤ c+x := by
    have hh : W ≤ z*W := Nat.le_mul_of_pos_left W hz
    rwa [← hs] at hh
  have hsum : x+c ≤ x*c+1 := positive_add_le_mul_add_one hx hc
  have hxc : 1 ≤ x*c := Nat.mul_pos hx hc
  have hsum2 : c+x ≤ 2*(x*c) := by omega
  have hK : x*c ≤ x*y*c := Nat.mul_le_mul_right c (Nat.le_mul_of_pos_right x hy)
  have heK : 4*(x*y*c) = p+W := by simpa only [Nat.mul_assoc] using heq
  have hlt : x*y*c < p := by omega
  refine ⟨x*y*c,p*x*y*z,p*y*z*c,hsol,?_,?_,?_⟩
  · simp [Nat.mul_assoc]
  · simp [Nat.mul_assoc]
  · exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hKpos hlt)

end ESExperiment
