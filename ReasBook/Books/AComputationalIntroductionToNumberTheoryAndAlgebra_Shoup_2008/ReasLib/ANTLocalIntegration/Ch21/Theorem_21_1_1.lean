/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.ZMod.Units

/-!
# Theorem 21.1.1 — the polynomial freshman's dream over `ZMod n`

For `n > 1`, if `n` is prime then the identity `(X + a)^n = X^n + a` holds in `(ZMod n)[X]`
for every residue `a`, and if `n` is composite then there is a unit `a : (ZMod n)ˣ` for which
the identity fails. The prime direction is Mathlib's characteristic-`n` freshman's dream
`ZMod.expand_card`; the converse is the source's composite case.
-/

public section

open Polynomial

namespace ZMod

/-- Theorem 21.1.1 (1) (source equation (21.1)): if `n > 1` is prime, then for every
`a : ZMod n` the polynomial identity `(X + a)^n = X^n + a` holds in `(ZMod n)[X]`. -/
theorem polynomial_add_pow_prime_eq (n : ℕ) (hn : 1 < n) (hp : n.Prime) (a : ZMod n) :
    (X + C a : Polynomial (ZMod n)) ^ n = X ^ n + C a :=
  by
    letI : Fact n.Prime := ⟨hp⟩
    have hf : ∀ k : ℕ, (k : ZMod n) ^ n = k := by
      intro k
      induction k with
      | zero => simp [hp.ne_zero]
      | succ k ih => simp [Nat.cast_succ, add_pow_prime_eq hp, ih]
    have ha : a ^ n = a := by
      rw [← ZMod.natCast_zmod_val a]
      exact hf a.val
    rw [add_pow_prime_eq hp, ← map_pow, ha]
    simp

/-- The expansion form of `polynomial_add_pow_prime_eq`: for prime `n > 1`, expanding `X + a`
to the `n`-th power is the same as raising it to the `n`-th power. -/
theorem polynomial_add_pow_prime_eq_expand (n : ℕ) (hn : 1 < n) (hp : n.Prime) (a : ZMod n) :
    (expand (ZMod n) n (X + C a) : Polynomial (ZMod n)) = (X + C a) ^ n :=
  by
    rw [polynomial_add_pow_prime_eq n hn hp a, map_add, expand_X, expand_C]

/-- The converse of (21.1) holds for every unit of the composite residue ring. -/
theorem unit_polynomial_add_pow_ne (n : ℕ) (hn : 1 < n) (hnc : ¬ n.Prime)
    (a : (ZMod n)ˣ) :
    (X + C (a : ZMod n) : Polynomial (ZMod n)) ^ n ≠ X ^ n + C (a : ZMod n) :=
  by
    intro heq
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hlt : p < n := (Nat.not_prime_iff_minFac_lt hn).mp hnc
    have hcoef := congrArg (fun f : (ZMod n)[X] ↦ f.coeff p) heq
    have hprod : (a : ZMod n) ^ (n - p) * (n.choose p : ZMod n) = 0 := by
      simpa [coeff_X_add_C_pow, coeff_X_pow, coeff_C, hlt.ne, hlt.ne.symm, hp.ne_zero] using hcoef
    have hprod₁ : ((a ^ (n - p) : (ZMod n)ˣ) : ZMod n) * (n.choose p : ZMod n) =
        ((a ^ (n - p) : (ZMod n)ˣ) : ZMod n) * 0 := by
      simpa using hprod
    have hzero : (n.choose p : ZMod n) = 0 := (Units.mul_right_inj _).mp hprod₁
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (n.choose p) n).mp hzero
    have hp0 : 0 < p := hp.pos
    have hn0 : 0 < n := by omega
    have hnp : n - 1 + 1 = n := by omega
    have hpp : p - 1 + 1 = p := by omega
    have hid := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    rw [hnp, hpp, hc, Nat.mul_assoc] at hid
    have hdivC : p ∣ (n - 1).choose (p - 1) :=
      ⟨c, (Nat.eq_of_mul_eq_mul_left hn0 hid).trans (Nat.mul_comm c p)⟩
    have hrem : (n - 1) % p = p - 1 := by
      obtain ⟨b, hb⟩ := hpn
      have hbpos : 0 < b := by
        by_contra! hnob
        have hzero : b = 0 := by omega
        simp [hzero] at hb
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      have ht : n - 1 = (p - 1) + p * d := by
        rw [hb, Nat.mul_succ]
        omega
      rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    letI : Fact p.Prime := ⟨hp⟩
    have hsmall : p - 1 < p := by omega
    have hmod : (n - 1).choose (p - 1) ≡ 1 [MOD p] := by
      simpa [hrem, Nat.mod_eq_of_lt hsmall, Nat.div_eq_of_lt hsmall] using
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n - 1) (k := p - 1) (p := p))
    have hz : (n - 1).choose (p - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdivC
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    change (n - 1).choose (p - 1) % p = 1 % p at hmod
    omega

/-- Theorem 21.1.1 (2): if `n > 1` is composite, then there is a unit `a : (ZMod n)ˣ` for which
the identity `(X + a)^n = X^n + a` fails in `(ZMod n)[X]`; equivalently, the identity does not
hold for all `a` in the unit group `(ZMod n)ˣ`. -/
theorem exists_unit_polynomial_add_pow_ne (n : ℕ) (hn : 1 < n) (hnc : ¬ n.Prime) :
    ∃ a : (ZMod n)ˣ,
      (X + C (a : ZMod n) : Polynomial (ZMod n)) ^ n ≠ X ^ n + C (a : ZMod n) :=
  by
    exact ⟨1, unit_polynomial_add_pow_ne n hn hnc 1⟩

end ZMod
