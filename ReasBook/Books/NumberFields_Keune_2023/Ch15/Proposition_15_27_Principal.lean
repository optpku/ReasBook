/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NumberField.NFPower
open IsLocalRing Polynomial
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R]

def U (a : R) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk (Ideal.span {a})).toMonoidHom).ker

lemma mem_U {a : R} {u : Rˣ} : u ∈ U a ↔ a ∣ (u : R) - 1 := by
  rw [U,MonoidHom.mem_ker,← Units.val_inj]
  change Ideal.Quotient.mk (Ideal.span {a}) (u : R) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {a})),Ideal.Quotient.eq,Ideal.mem_span_singleton]

lemma exists_U {a : R} {u : Rˣ} : u ∈ U a ↔ ∃ x, (u : R) = 1 + a * x := by
  rw [mem_U]
  exact exists_congr fun x => by rw [sub_eq_iff_eq_add']

set_option maxHeartbeats 1200000 in
lemma expand (a : R) (n : ℕ) : ∃ Q : R[X], ∀ x : R,
    (1 + a * x)^n = 1 + (n:R)*(a*x) + (a*x)^2 * Q.eval x := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨C (n:R) + Q*(1+C a * X),fun x => ?_⟩
    rw [pow_succ,hQ]
    simp only [eval_add,eval_mul,eval_C,eval_one,eval_X,Nat.cast_succ]
    ring

variable [IsLocalRing R] {π : R}

lemma perturb_unit (hπ : π ∈ maximalIdeal R) (x : R) : IsUnit (1 + π*x) := by
  by_contra h
  have h1 := (maximalIdeal R).sub_mem h ((maximalIdeal R).mul_mem_right x hπ)
  rw [add_sub_cancel_right] at h1
  exact (show ¬IsUnit (1:R) from h1) isUnit_one

set_option maxHeartbeats 1200000 in
/-- The reduction of the equation is linear. Iterate the resulting contraction. -/
lemma lift [IsAdicComplete (maximalIdeal R) R] (hπ : π ∈ maximalIdeal R) (Q : R[X]) (y : R) :
    ∃ x : R, x + π * Q.eval x = y := by
  let I := maximalIdeal R
  let F : R → R := fun x => y - π * Q.eval x
  have step {x z : R} {m : ℕ} (h : x - z ∈ I ^ m) : F x - F z ∈ I ^ (m+1) := by
    rw [pow_succ']
    have hq := (I^m).mem_of_dvd (Polynomial.sub_dvd_eval_sub x z Q) h
    rw [show F x - F z = -(π * (Q.eval x - Q.eval z)) by dsimp [F]; ring]
    exact (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_mul hπ hq)
  let c : ℕ → R := fun n => Nat.recOn n y (fun _ b => F b)
  have hc : ∀ m n, m ≤ n → c m - c n ∈ I ^ m := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      cases n with
      | zero => omega
      | succ n => exact step (ih n (by omega))
  have hC (m n : ℕ) (hmn : m ≤ n) : c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.sub_mem]
    exact hc m n hmn
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' c (hC _ _)
  have hz : x - F x = 0 := by
    refine IsHausdorff.haus' (I := I) _ (fun m => ?_)
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.zero]
    have hx' (n) : x - c n ∈ I ^ n := by
      have h := (hx n).symm
      rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,SModEq.sub_mem] at h
      exact h
    have hs : x - F x ∈ I ^ (m+1) := by
      rw [show x - F x = (x - c (m+1)) - (F x - F (c m)) by
            change x - F x = x - F (c m) - (F x - F (c m)); ring]
      exact Ideal.sub_mem _ (hx' _) (step (hx' m))
    exact Ideal.pow_le_pow_right (Nat.le_succ m) hs
  exact ⟨x,eq_sub_iff_add_eq.mp (sub_eq_zero.mp hz)⟩

variable [IsDomain R]

lemma adapted (n : ℕ) (π : R) : ∃ Q : R[X], ∀ x : R,
    (1 + (n*π) * x)^n = 1 + (n*π*n) * (x + π * (x^2 * Q.eval x)) := by
  obtain ⟨Q,hQ⟩ := expand (n*π) n
  exact ⟨Q,fun x => by rw [hQ]; ring⟩

set_option maxHeartbeats 1200000 in
lemma power_image [IsAdicComplete (maximalIdeal R) R] (n : ℕ)
    (hπ : π ∈ maximalIdeal R) :
    (U (n*π)).map (powMonoidHom n) = U (n*π*n) := by
  obtain ⟨Q,hQ⟩ := adapted n π
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx⟩ := exists_U.mp hv
    refine exists_U.mpr ⟨x + π * (x^2 * Q.eval x),?_⟩
    change ((v ^ n : Rˣ) : R) = _
    rw [Units.val_pow_eq_pow_val,hx,hQ]
  · intro hu
    obtain ⟨y,hy⟩ := exists_U.mp hu
    obtain ⟨x,hx⟩ := lift hπ (X^2 * Q) y
    simp only [eval_mul,eval_pow,eval_X] at hx
    have ht := perturb_unit ((maximalIdeal R).mul_mem_left (n:R) hπ) x
    refine ⟨ht.unit,exists_U.mpr ⟨x,rfl⟩,Units.ext ?_⟩
    change ((ht.unit ^ n : Rˣ) : R) = _
    rw [Units.val_pow_eq_pow_val,IsUnit.unit_spec,hQ,hx,hy]

set_option maxHeartbeats 1200000 in
lemma power_kernel (n : ℕ) (hn : (n : R) ≠ 0) (hπ : π ∈ maximalIdeal R) (h0 : π ≠ 0)
    {u : Rˣ} (hu : u ∈ U (n * π)) (h : u ^ n = 1) : u = 1 := by
  obtain ⟨Q,hQ⟩ := adapted n π
  obtain ⟨x,hx⟩ := exists_U.mp hu
  have he := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val,hx,hQ,Units.val_one,add_eq_left] at he
  have hh := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hn h0) hn)
  rw [show x + π * (x^2 * Q.eval x) = x * (1 + π * (x * Q.eval x)) by ring] at hh
  have hz := (mul_eq_zero.mp hh).resolve_right (perturb_unit hπ (x * Q.eval x)).ne_zero
  exact Units.ext (by simp [hx,hz])

end NumberField.NFPower
