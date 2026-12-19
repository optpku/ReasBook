/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ESExperiment

/-- A direct unit-fraction construction underlying the general R image. -/
theorem general_R_witness_solution {p x y z c w : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : 0 < c)
    (he : 4 * x * y * c = p + w) (hs : c + x = z * w) :
    Solution p (x*y*c) (p*x*y*z) (p*y*z*c) := by
  refine ⟨hp, by positivity, by positivity, by positivity, ?_⟩
  calc
    4*(x*y*c)*(p*x*y*z)*(p*y*z*c) =
        (p*p*x*y*y*z*z*c)*(4*x*y*c) := by ring
    _ = (p*p*x*y*y*z*z*c)*(p+w) := by rw [he]
    _ = (p*p*x*y*y*z*c)*(p*z+(c+x)) := by rw [hs]; ring
    _ = p*((p*x*y*z)*(p*y*z*c)+(x*y*c)*(p*y*z*c)+(x*y*c)*(p*x*y*z)) := by ring

/-- Type C's congruence produces an actual ES solution without appealing
to an unspecified external parametrization. -/
theorem cCongruence_solution {p d m : ℕ} (hp : 0 < p) (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ p + 4 * d ^ 2) :
    ∃ c : ℕ, 0 < c ∧ Solution p (d*c) (d*m*p) (c*m*p) := by
  obtain ⟨w, hw⟩ := hdiv
  have hA : 0 < 4*d*m := by positivity
  have hsplit : 4*d*m = (4*d*m-1)+1 := by omega
  have hlin : (4*d*m)*w = p+4*d^2+w := by
    calc
      (4*d*m)*w = ((4*d*m-1)+1)*w := by rw [← hsplit]
      _ = (4*d*m-1)*w+w := by ring
      _ = p+4*d^2+w := by rw [← hw]
  have hmd : d < m*w := by
    by_contra h
    have hle : m*w ≤ d := by omega
    have hh := Nat.mul_le_mul_left (4*d) hle
    have hl : 4*d*(m*w) = p+4*d^2+w := by simpa only [Nat.mul_assoc] using hlin
    nlinarith
  let c := m*w-d
  have hc : 0 < c := by dsimp [c]; omega
  have hs : c+d = m*w := by dsimp [c]; omega
  have he : 4*d*1*c = p+w := by
    have hlin' : 4*d*(m*w) = p+4*d^2+w := by simpa only [Nat.mul_assoc] using hlin
    rw [← hs] at hlin'
    nlinarith
  refine ⟨c, hc, ?_⟩
  simpa only [Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    general_R_witness_solution hp hd (by decide) hm hc he hs

theorem cCongruence_hasES {p d m : ℕ} (hp : 0 < p) (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ p + 4 * d ^ 2) : HasES p := by
  obtain ⟨c,hc,hsol⟩ := cCongruence_solution hp hd hm hdiv
  exact ⟨d*c,d*m*p,c*m*p,hsol⟩

theorem cCongruence_hasTypeC {p d m : ℕ} (hp : 0 < p) (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ p + 4 * d ^ 2) : HasTypeC p := by
  obtain ⟨c,hc,hsol⟩ := cCongruence_solution hp hd hm hdiv
  exact ⟨d,c,m,hd,hc,hm,hsol⟩

theorem hasTypeC_hasES {p : ℕ} (h : HasTypeC p) : HasES p := by
  obtain ⟨u,v,w,hu,hv,hw,hsol⟩ := h
  exact ⟨u*v,u*w*p,v*w*p,hsol⟩

theorem exists_CCongruence_hasTypeC {p : ℕ} (hp : 0 < p)
    (h : ∃ d : ℕ, 0 < d ∧ CCongruence p d) : HasTypeC p := by
  obtain ⟨d,hd,m,hm,hdiv⟩ := h
  exact cCongruence_hasTypeC hp hd hm hdiv

/-- Clearing and cancelling the positive denominator product in Type C. -/
theorem typeCWith_cleared {p u v w : ℕ} (h : TypeCWith p u v w) :
    4*u*v*w = u+p*w+v := by
  obtain ⟨hu,hv,hw,hsol⟩ := h
  have hp : 0 < p := hsol.1
  have hF : 0 < p*p*u*v*w := by positivity
  apply Nat.eq_of_mul_eq_mul_left hF
  calc
    (p*p*u*v*w)*(4*u*v*w) = 4*(u*v)*(u*w*p)*(v*w*p) := by ring
    _ = p*((u*w*p)*(v*w*p)+(u*v)*(v*w*p)+(u*v)*(u*w*p)) := hsol.2.2.2.2
    _ = (p*p*u*v*w)*(u+p*w+v) := by ring

theorem typeCWith_congruence {p u v w : ℕ} (h : TypeCWith p u v w) :
    CCongruence p u := by
  have he := typeCWith_cleared h
  have hfour : 1 ≤ 4*u*w := Nat.mul_pos (Nat.mul_pos (by decide) h.1) h.2.2.1
  have hq : ((4*u*w-1 : ℕ) : ℤ) = 4*(u:ℤ)*w-1 := by
    rw [Nat.cast_sub hfour]
    push_cast
    ring
  have hez : (4:ℤ)*u*v*w = u+p*w+v := by exact_mod_cast he
  have hscaled := congrArg (fun z : ℤ => 4*(u:ℤ)*z) hez
  have hdv : ((4*u*w-1 : ℕ) : ℤ) ∣ ((p+4*u^2 : ℕ) : ℤ) := by
    refine ⟨4*(u:ℤ)*v-p, ?_⟩
    rw [hq]
    push_cast
    nlinarith [hscaled]
  exact ⟨w,h.2.2.1,by exact_mod_cast hdv⟩

theorem hasTypeC_exists_congruence {p : ℕ} (h : HasTypeC p) :
    ∃ d : ℕ, 0 < d ∧ CCongruence p d := by
  obtain ⟨u,v,w,h⟩ := h
  exact ⟨u,h.1,typeCWith_congruence h⟩

/-- The factorization in part (iv) of Theorem 9 recovered from its actual solution. -/
theorem typeC_factor_condition {k : ℕ} (h : HasTypeC (4 * k + 1)) :
    ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a*b=k+1+t ∧ (3+4*t) ∣ a+b := by
  obtain ⟨u,v,w,h⟩ := h
  have he := typeCWith_cleared h
  have he' : (4*u*v)*w = (4*k+1)*w+(u+v) := by
    simpa only [Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
  have hlt : 4*k+1 < 4*u*v := Nat.lt_of_mul_lt_mul_right
    (by have hu:=h.1; have hv:=h.2.1; omega : (4*k+1)*w < (4*u*v)*w)
  let W := 4*u*v-(4*k+1)
  have hW : W+(4*k+1) = 4*u*v := by dsimp [W]; omega
  have hsum : w*W = u+v := by
    have hh : w*(W+(4*k+1)) = (4*u*v)*w := by rw [hW]; ring
    rw [Nat.mul_add, he'] at hh
    have hcomm : w*(4*k+1) = (4*k+1)*w := by ring
    omega
  have hWfour : W+(4*k+1) = 4*(u*v) := by simpa only [Nat.mul_assoc] using hW
  let t := W/4
  have hWt : W = 3+4*t := by dsimp [t]; omega
  have hprod : u*v = k+1+t := by
    have hW' : W+(4*k+1) = 4*(u*v) := by simpa only [Nat.mul_assoc] using hW
    omega
  refine ⟨t,u,v,h.1,h.2.1,hprod,w,?_⟩
  rw [← hWt]
  simpa only [Nat.mul_comm] using hsum.symm

theorem inS_of_typeC_factor {k : ℕ}
    (h : ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ a + b) :
    InS (4*k+1) := by
  obtain ⟨t,a,b,ha,hb,hab,m,hm⟩ := h
  have habz : (a:ℤ)*b = k+1+t := by exact_mod_cast hab
  have hmz : (a:ℤ)+b = (3+4*(t:ℤ))*m := by exact_mod_cast hm
  refine ⟨a,m,t,?_⟩
  push_cast
  calc
    (4:ℤ)*k+1 = 4*((k:ℤ)+1+t)-(3+4*(t:ℤ)) := by ring
    _ = 4*((a:ℤ)*b)-(3+4*(t:ℤ)) := by rw [← habz]
    _ = 4*(a:ℤ)*((a:ℤ)+b)-(3+4*(t:ℤ))-4*(a:ℤ)^2 := by ring
    _ = 4*(a:ℤ)*((3+4*(t:ℤ))*m)-(3+4*(t:ℤ))-4*(a:ℤ)^2 := by rw [hmz]
    _ = R a 1 t m := by dsimp [R]; ring

theorem inS_exists_congruence {p : ℕ} (hp : 0 < p) (h : InS p) :
    ∃ d : ℕ, 0 < d ∧ CCongruence p d := by
  obtain ⟨x,z,t,he⟩ := h
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp
  have hx : 0 < x := by
    by_contra h
    have hz : x=0 := by omega
    subst x
    simp [R] at he
    omega
  have hz : 0 < z := by
    by_contra h
    have hz : z=0 := by omega
    subst z
    simp [R] at he
    nlinarith [sq_nonneg (x:ℤ)]
  have hfour : 1 ≤ 4*x*z := Nat.mul_pos (Nat.mul_pos (by decide) hx) hz
  have hq : ((4*x*z-1 : ℕ) : ℤ) = 4*(x:ℤ)*z-1 := by
    rw [Nat.cast_sub hfour]
    push_cast
    ring
  have hdv : ((4*x*z-1 : ℕ) : ℤ) ∣ ((p+4*x^2 : ℕ) : ℤ) := by
    refine ⟨3+4*(t:ℤ), ?_⟩
    rw [hq]
    push_cast
    rw [he]
    dsimp [R]
    ring
  exact ⟨x,hx,z,hz,by exact_mod_cast hdv⟩

theorem all_typeC_equivalences : Items.item48 := by
  intro k
  have hcongC : (∃ d : ℕ, 0 < d ∧ CCongruence (4*k+1) d) ↔ HasTypeC (4*k+1) :=
    ⟨exists_CCongruence_hasTypeC (by omega),hasTypeC_exists_congruence⟩
  have hSC : InS (4*k+1) ↔ HasTypeC (4*k+1) := by
    constructor
    · intro h
      exact hcongC.mp (inS_exists_congruence (by omega) h)
    · intro h
      exact inS_of_typeC_factor (typeC_factor_condition h)
  refine ⟨hSC.trans hcongC.symm,hcongC,?_⟩
  constructor
  · exact typeC_factor_condition
  · intro h
    exact hSC.mp (inS_of_typeC_factor h)

end ESExperiment
