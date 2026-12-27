/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public noncomputable section
namespace NFSign
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

/-- Repeated logarithmic differentiation evaluated at 1. -/
def mom (p : ℕ) : ℕ → (ZMod p)[X] →+ ZMod p
  | 0 => (evalRingHom 1).toAddMonoidHom
  | n+1 => (mom p n).comp ((AddMonoidHom.mulLeft X).comp derivative.toAddMonoidHom)

lemma mom_zero (f : (ZMod p)[X]) : mom p 0 f = f.eval 1 := rfl
lemma mom_succ (k : ℕ) (f : (ZMod p)[X]) :
    mom p (k+1) f = mom p k (X * derivative f) := rfl

set_option maxHeartbeats 1200000 in
lemma mom_shift (k : ℕ) (f : (ZMod p)[X]) :
    mom p k ((X - 1)^k * f) = (k.factorial : ZMod p) * f.eval 1 := by
  induction k generalizing f with
  | zero => simp [mom_zero]
  | succ k ih =>
    have e : X * derivative ((X-1)^(k+1)*f) =
        (X-1)^k * (X * (C ((k+1 : ℕ) : ZMod p) * f + (X-1) * derivative f)) := by
      rw [derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_one,
        Nat.add_sub_cancel,pow_succ]
      push_cast
      ring
    rw [mom_succ,e,ih,Nat.factorial_succ]
    simp
    ring

set_option maxHeartbeats 1200000 in
lemma mom_term (k j : ℕ) (c : ZMod p) :
    mom p k (C c * X^j) = c * (j:ZMod p)^k := by
  induction k generalizing c with
  | zero => simp [mom_zero]
  | succ k ih =>
    have e : X * derivative (C c * X^j) = C (c*j) * X^j := by
      cases j with
      | zero => simp
      | succ j =>
        rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,pow_succ,map_mul]
        simp only [Nat.cast_succ,map_add,map_one]
        ring
    rw [mom_succ,e,ih,pow_succ]
    ring

set_option maxHeartbeats 1200000 in
lemma mom_equal {z : ℂ} (hz : IsPrimitiveRoot z p) (k : ℕ) (hk : k < p - 1)
    (f g : ℤ[X]) (h : aeval z f = aeval z g) :
    mom p k (f.map (Int.castRingHom (ZMod p))) =
    mom p k (g.map (Int.castRingHom (ZMod p))) := by
  have hd : cyclotomic p ℤ ∣ f - g := by
    rw [cyclotomic_eq_minpoly hz hp.out.pos]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.out.pos) (by rw [map_sub,h,sub_self])
  have he : cyclotomic p (ZMod p) = (X - 1)^(p-1) := by
    simpa using cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) (p := p)
      (n := 1) hp.out.not_dvd_one
  have dv := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hd
  rw [map_cyclotomic,he] at dv
  obtain ⟨w, hw⟩ := dvd_trans (pow_dvd_pow (X-1 : (ZMod p)[X]) hk) dv
  rw [pow_succ,mul_assoc] at hw
  rw [← sub_eq_zero,← map_sub, ← Polynomial.map_sub,hw,mom_shift]
  simp
end NFSign
