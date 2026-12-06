/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_Splits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1_PowerMap
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_2_Core
import Mathlib.Tactic.Linarith
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_1

/-!
# Source §10.4, Lemma 10.4.2: the CRT-coordinate split analysis for `n = p * q`

Source (Shoup, §10.4, special case `n = p * q` with `p`, `q` distinct primes congruent to `3`
mod `4`, `f = t * 2 ^ h` a non-zero multiple of the exponent of `(ZMod n)ˣ` with `t` odd, encoded
here by `(p - 1) / 2 ∣ t` and `(q - 1) / 2 ∣ t`): for a sampled residue `α ∈ Zₙ⁺ \ G`, where
`G = tPowerPreimage n t` is the preimage of `{±1}` under the `t`-power map `ρ`,

* if `α` is not a unit (`α ∉ Zₙ*`), then `gcd(rep(α), n)` is a non-trivial divisor of `n`, so the
  algorithm splits `n`;
* if `α ∈ Zₙ* \ G`, then `β = α ^ t = ρ(α)` satisfies `β ≠ ±1`, and the Chinese remainder ring
  isomorphism `θ : ZMod (p * q) ≃+* ZMod p × ZMod q` sends `β` to `(-1, 1)` or `(1, -1)`; in the
  first case `θ(β + 1) = (0, 2)` and `gcd(rep(β) + 1, n) = p`, in the second `θ(β + 1) = (2, 0)`
  and `gcd(rep(β) + 1, n) = q`, so in either case the algorithm splits `n`.

The Chinese remainder isomorphism `θ` of the source is mathlib's `ZMod.chineseRemainder`, the
representative `rep(·)` is `ZMod.val`, and the split vocabulary is the existing `Ch10.splits`
(`Ch10/Proposition_10_4_1_Splits.lean`); the source's `Zₙ⁺` is `Ch10.millerRabinNonzero n` and
`G` is `Ch10.tPowerPreimage n t` (`Ch10/Proposition_10_4_1_PowerMap.lean`). The opposite-sign clauses restore the source's odd-prime hypotheses.
-/

@[expose] public section

namespace Ch10

open ZMod

/-- Lemma 10.4.2 (1): the non-unit branch for `n = p * q`. If the algorithm samples
`α ∈ Zₙ⁺ = millerRabinNonzero (p * q)` that is not a unit modulo `n`, then `gcd(rep(α), n)` is a
non-trivial divisor of `n`, i.e. `splits (p * q) (Nat.gcd α.val (p * q))`; in the source's words,
"if `α ∉ Zₙ*`, then `gcd(rep(α), n)` is a non-trivial divisor of `n`, and the algorithm splits
`n`". -/
theorem splits_gcd_val_of_not_isUnit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (α : ZMod (p * q)) (hα : α ∈ millerRabinNonzero (p * q)) (hαu : ¬ IsUnit α) :
    splits (p * q) (Nat.gcd α.val (p * q)) := by
  letI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have ha0 : α.val ≠ 0 := fun hz ↦ (mem_millerRabinNonzero _ _).mp hα ((ZMod.val_eq_zero α).mp hz)
  have halt := ZMod.val_lt α
  have hdiv := Nat.gcd_dvd_left α.val (p * q)
  have hne : Nat.gcd α.val (p * q) ≠ 1 := by
    intro h
    apply hαu
    rw [← ZMod.natCast_zmod_val α]
    exact (ZMod.isUnit_iff_coprime _ _).mpr h
  exact ⟨Nat.gcd_dvd_right _ _,
    by have := Nat.gcd_pos_of_pos_right α.val (Nat.mul_pos hp.pos hq.pos); omega,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdiv).trans_lt halt⟩

private theorem gcd_prime_product_of_dvd {p q x : ℕ} (hq : q.Prime)
    (hp : p ∣ x) (hnq : ¬q ∣ x) : Nat.gcd x (p * q) = p := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hp (dvd_mul_right _ _))
  have hcop : (Nat.gcd x (p * q)).Coprime q :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      ((hq.coprime_iff_not_dvd.mpr hnq).symm)
  exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)

private theorem not_dvd_two_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬q ∣ 2 := by
  intro h
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
  have hlo := hq.two_le
  omega

/-- Lemma 10.4.2 (2): the first CRT-coordinate case for `n = p * q`. If `β : ZMod (p * q)` has
Chinese remainder image `θ(β) = (-1, 1)` under `θ = ZMod.chineseRemainder`, then `β + 1` has image
`θ(β + 1) = (0, 2)`, so `gcd(rep(β) + 1, n) = p`: `Nat.gcd (β.val + 1) (p * q) = p`. This is the
source's "In the first case, `θ(β + 1) = (0, 2)`, and so `gcd(rep(β) + 1, n) = p`". -/
theorem gcd_eq_p_of_crtComponent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hq2 : q ≠ 2) (hcop : p.Coprime q) (β : ZMod (p * q))
    (hβ : ZMod.chineseRemainder hcop β = ((-1 : ZMod p), (1 : ZMod q))) :
    Nat.gcd (β.val + 1) (p * q) = p := by
  letI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h : (((β.val + 1 : ℕ) : ZMod p), ((β.val + 1 : ℕ) : ZMod q)) =
      ((0 : ZMod p), (2 : ZMod q)) := by
    calc
      _ = ZMod.chineseRemainder hcop ((β.val + 1 : ℕ) : ZMod (p*q)) := by
        rw [map_natCast]
        rfl
      _ = _ := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, map_add, map_one, hβ]
        ext <;> simp [one_add_one_eq_two]
  apply gcd_prime_product_of_dvd hq ((ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.fst h))
  intro hd
  exact not_dvd_two_of_odd_prime hq hq2 ((ZMod.natCast_eq_zero_iff 2 q).mp
    ((congrArg Prod.snd h).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))

/-- Lemma 10.4.2 (3): the second CRT-coordinate case for `n = p * q`. If `β : ZMod (p * q)` has
Chinese remainder image `θ(β) = (1, -1)` under `θ = ZMod.chineseRemainder`, then `β + 1` has image
`θ(β + 1) = (2, 0)`, so `gcd(rep(β) + 1, n) = q`: `Nat.gcd (β.val + 1) (p * q) = q`. -/
theorem gcd_eq_q_of_crtComponent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hcop : p.Coprime q) (β : ZMod (p * q))
    (hβ : ZMod.chineseRemainder hcop β = ((1 : ZMod p), (-1 : ZMod q))) :
    Nat.gcd (β.val + 1) (p * q) = q := by
  letI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h : (((β.val + 1 : ℕ) : ZMod p), ((β.val + 1 : ℕ) : ZMod q)) =
      ((2 : ZMod p), (0 : ZMod q)) := by
    calc
      _ = ZMod.chineseRemainder hcop ((β.val + 1 : ℕ) : ZMod (p*q)) := by
        rw [map_natCast]
        rfl
      _ = _ := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, map_add, map_one, hβ]
        ext <;> simp [one_add_one_eq_two]
  calc
    Nat.gcd (β.val + 1) (p * q) = Nat.gcd (β.val + 1) (q * p) :=
      congrArg (Nat.gcd (β.val + 1)) (Nat.mul_comm p q)
    _ = q := by
      apply gcd_prime_product_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.snd h))
      intro hd
      exact not_dvd_two_of_odd_prime hp hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp
        ((congrArg Prod.fst h).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))

/-- Lemma 10.4.2 (4): the packaged unit branch for `n = p * q`. If `β = α ^ t` has Chinese
remainder image `θ(β) = (-1, 1)` or `θ(β) = (1, -1)`, then the gcd `gcd(rep(β) + 1, n)` of
`Lemma 10.4.2 (2)`/`(3)` splits `n`: `splits (p * q) (Nat.gcd (β.val + 1) (p * q))`. This is the
source's closing "In either case, the algorithm splits `n`". -/
theorem splits_of_crtComponent_or {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hcop : p.Coprime q) (β : ZMod (p * q))
    (hβ : ZMod.chineseRemainder hcop β = ((-1 : ZMod p), (1 : ZMod q)) ∨
      ZMod.chineseRemainder hcop β = ((1 : ZMod p), (-1 : ZMod q))) :
    splits (p * q) (Nat.gcd (β.val + 1) (p * q)) := by
  rcases hβ with h | h
  · rw [gcd_eq_p_of_crtComponent hp hq hpq hq2 hcop β h]
    exact ⟨dvd_mul_right _ _, hp.one_lt, by nlinarith [hp.one_lt, hq.one_lt]⟩
  · rw [gcd_eq_q_of_crtComponent hp hq hpq hp2 hcop β h]
    exact ⟨dvd_mul_left _ _, hq.one_lt, by nlinarith [hp.one_lt, hq.one_lt]⟩

/-- Lemma 10.4.2 (5): the unit branch of the source, locating `β = α ^ t = ρ(α)` in the CRT
coordinates. For `n = p * q` with `p`, `q` distinct primes congruent to `3` mod `4` and `t` odd
with `(p - 1) / 2 ∣ t`, `(q - 1) / 2 ∣ t`, a unit `α ∈ Zₙ* \ G`, i.e. an `α` with
`α ∉ tPowerPreimage (p * q) t`, has `θ(α ^ t) = (-1, 1)` or `θ(α ^ t) = (1, -1)` under
`θ = ZMod.chineseRemainder`: the source's "by the observations in the previous paragraph, we
have `θ(β) = (-1, 1)` or `θ(β) = (1, -1)`", where the previous observation is Lemma 10.4.1. -/
theorem crtComponent_pow_of_unit_notMem_tPowerPreimage {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hcop : p.Coprime q)
    (ht : Odd t) (hpt : (p - 1) / 2 ∣ t) (hqt : (q - 1) / 2 ∣ t)
    (α : (ZMod (p * q))ˣ) (hα : α ∉ tPowerPreimage (p * q) t) :
    ZMod.chineseRemainder hcop (((α ^ t : (ZMod (p * q))ˣ) : ZMod (p * q))) =
        ((-1 : ZMod p), (1 : ZMod q)) ∨
      ZMod.chineseRemainder hcop (((α ^ t : (ZMod (p * q))ˣ) : ZMod (p * q))) =
        ((1 : ZMod p), (-1 : ZMod q)) := by
  let θ := ZMod.chineseRemainder hcop
  let left : (ZMod (p*q))ˣ →* (ZMod p)ˣ :=
    Units.map ((RingHom.fst (ZMod p) (ZMod q)).comp θ.toRingHom).toMonoidHom
  let right : (ZMod (p*q))ˣ →* (ZMod q)ˣ :=
    Units.map ((RingHom.snd (ZMod p) (ZMod q)).comp θ.toRingHom).toMonoidHom
  have hp' : ((θ ((↑(α ^ t) : ZMod (p*q)))).1 = 1 ∨
      (θ ((↑(α ^ t) : ZMod (p*q)))).1 = -1) := by
    rcases tPower_eq_one_or_neg_one hp hp4 hpt (left α) with h | h
    · left
      have h' : left (α ^ t) = 1 := by rwa [map_pow]
      exact congrArg Units.val h'
    · right
      have h' : left (α ^ t) = -1 := by rwa [map_pow]
      exact congrArg Units.val h'
  have hq' : ((θ ((↑(α ^ t) : ZMod (p*q)))).2 = 1 ∨
      (θ ((↑(α ^ t) : ZMod (p*q)))).2 = -1) := by
    rcases tPower_eq_one_or_neg_one hq hq4 hqt (right α) with h | h
    · left
      have h' : right (α ^ t) = 1 := by rwa [map_pow]
      exact congrArg Units.val h'
    · right
      have h' : right (α ^ t) = -1 := by rwa [map_pow]
      exact congrArg Units.val h'
  change α ^ t ∉ Subgroup.zpowers (-1 : (ZMod (p*q))ˣ) at hα
  rcases hp' with h1 | h1 <;> rcases hq' with h2 | h2
  · exfalso
    have h : α ^ t = 1 := Units.ext (θ.injective (by
      change θ (↑(α ^ t)) = θ 1
      rw [map_one]
      exact Prod.ext h1 h2))
    apply hα
    rw [h]
    exact Subgroup.one_mem _
  · exact Or.inr (Prod.ext h1 h2)
  · exact Or.inl (Prod.ext h1 h2)
  · exfalso
    have h : α ^ t = -1 := Units.ext (θ.injective (by
      change θ (↑(α ^ t)) = θ (-1)
      rw [map_neg, map_one]
      exact Prod.ext h1 h2))
    apply hα
    rw [h]
    exact Subgroup.mem_zpowers _

end Ch10

-- Reused canonical owners behind the statements (existing mathlib/project API,
-- no new declarations).
#check @ZMod.chineseRemainder
#check @ZMod.val
#check @Nat.gcd
#check @IsUnit
#check @Ch10.splits
#check @Ch10.splits_gcd
#check @Ch10.millerRabinNonzero
#check @Ch10.tPowerPreimage
#check @Ch10.tPowerPreimage_mem_iff
#check @Ch10.algorithm_10_4_2
#check @Ch10.algorithm_10_4_2_mem_splits
