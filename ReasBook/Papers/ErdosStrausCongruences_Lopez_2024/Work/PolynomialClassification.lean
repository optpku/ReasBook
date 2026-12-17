/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Statements
import ErdosStrausCongruences_Lopez_2024.Work.TypeAEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ESExperiment

private theorem modulus_cast {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    ((4*y*x-1 : ℕ) : ℤ) = 4*(y:ℤ)*x-1 := by
  have h : 1 ≤ 4*y*x := Nat.mul_pos (Nat.mul_pos (by decide) hy) hx
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem inP_iff_typeB {p : ℕ} (hp : 0 < p) (hmod : p % 4 = 1) :
    InP p ↔ TypeB p := by
  constructor
  · rintro ⟨x,y,t,he⟩
    have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
    have hx : 0 < x := by
      by_contra h
      have hz : x=0 := by omega
      subst x
      simp [P] at he
      omega
    have hy : 0 < y := by
      by_contra h
      have hz : y=0 := by omega
      subst y
      simp [P] at he
      omega
    have hdv : ((4*y*x-1 : ℕ) : ℤ) ∣ ((p+x : ℕ) : ℤ) := by
      refine ⟨3+4*(t:ℤ)-(x:ℤ), ?_⟩
      rw [modulus_cast hx hy]
      push_cast
      rw [he]
      dsimp [P]
      ring
    have hnat : (4*y*x-1) ∣ p+x := by exact_mod_cast hdv
    exact ⟨y,hy,(typeBAt_iff_congruence p y hp hy).mpr ⟨x,hx,hnat⟩⟩
  · rintro ⟨d,hd,u,v,hu,hv,he⟩
    let t := (u+v)/4
    have hs : u+v = 3+4*t := by dsimp [t]; omega
    have hez : (4:ℤ)*(d*(u*v)) = p+u+v := by exact_mod_cast he
    have hsz : (u:ℤ)+(v:ℤ) = 3+4*(t:ℤ) := by exact_mod_cast hs
    refine ⟨u,d,t,?_⟩
    dsimp [P]
    rw [← hsz]
    nlinarith [hez]

theorem inQ_implies_hasTypeA {p : ℕ} (hp : 0 < p) (h : InQ p) : HasTypeA p := by
  obtain ⟨x,y,t,he⟩ := h
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
  have hx : 0 < x := by
    by_contra h
    have hz : x=0 := by omega
    subst x
    simp [Q] at he
    omega
  have hy : 0 < y := by
    by_contra h
    have hz : y=0 := by omega
    subst y
    simp [Q] at he
    omega
  have hdv : ((4*y*x-1 : ℕ) : ℤ) ∣ ((p+4*y : ℕ) : ℤ) := by
    refine ⟨3+4*(t:ℤ), ?_⟩
    rw [modulus_cast hx hy]
    push_cast
    rw [he]
    dsimp [Q]
    ring
  have hnat : (4*y*x-1) ∣ p+4*y := by exact_mod_cast hdv
  obtain ⟨u,v,hu,hv,heq⟩ := typeA_cleared_of_congruence hp hy hx hnat
  exact ⟨y,u,v,hy,hu,hv,heq⟩

theorem inQ_iff_hasTypeA_prime {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    InQ p ↔ HasTypeA p := by
  constructor
  · exact inQ_implies_hasTypeA hp.pos
  · intro hA
    let k := p/4
    have hpk : p = 4*k+1 := by dsimp [k]; omega
    have hAprime : Nat.Prime (4*k+1) := by rw [← hpk]; exact hp
    have hAk : HasTypeA (4*k+1) := by rw [← hpk]; exact hA
    obtain ⟨t,w,hw,hdiv,hcong⟩ := (hasTypeA_iff_ACriterion_prime k hAprime).mp hAk
    obtain ⟨e,he⟩ := hdiv
    obtain ⟨c,hc⟩ := hcong
    have hez : (k:ℤ)+1+t = (w:ℤ)*e := by exact_mod_cast he
    have hcz : (w:ℤ)+1 = (3+4*(t:ℤ))*c := by exact_mod_cast hc
    have hpz : (p:ℤ) = 4*(k:ℤ)+1 := by exact_mod_cast hpk
    refine ⟨c,e,t,?_⟩
    calc
      (p:ℤ) = 4*((k:ℤ)+1+t)-(3+4*(t:ℤ)) := by omega
      _ = 4*((w:ℤ)*e)-(3+4*(t:ℤ)) := by rw [hez]
      _ = (4*(e:ℤ))*((w:ℤ)+1)-(3+4*(t:ℤ))-4*(e:ℤ) := by ring
      _ = (4*(e:ℤ))*((3+4*(t:ℤ))*c)-(3+4*(t:ℤ))-4*(e:ℤ) := by rw [hcz]
      _ = Q c e t := by dsimp [Q]; ring

end ESExperiment
