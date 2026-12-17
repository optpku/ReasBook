/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.Divisors
public import Lean.Elab.Tactic.Omega
@[expose] public section

/-!
Positive-input unitary divisors, with an explicit totalization at zero.
For positive a, IsUnitaryDivisor a d is precisely the paper's positive-divisor
condition. At zero only 1 qualifies; unitaryDivisors 0 = {1}. This zero convention
supports total gcd functions and is not a claim made by the source paper.
-/
namespace Nat

structure UnitaryDivisor (a : ℕ) where
  val : ℕ
  cofactor : ℕ
  val_pos : 0 < val
  val_mul_cofactor : a = val * cofactor
  coprime_val_cofactor : Nat.Coprime val cofactor

namespace UnitaryDivisor
variable {a : ℕ}
theorem cofactor_eq (D : UnitaryDivisor a) : D.cofactor = a / D.val := by
  calc D.cofactor = (D.val * D.cofactor) / D.val :=
         (Nat.mul_div_cancel_left _ D.val_pos).symm
       _ = a / D.val := congrArg (fun z ↦ z / D.val) D.val_mul_cofactor.symm
theorem val_dvd (D : UnitaryDivisor a) : D.val ∣ a :=
  ⟨D.cofactor, D.val_mul_cofactor⟩
theorem val_mem_divisors (D : UnitaryDivisor a) (ha : a ≠ 0) : D.val ∈ a.divisors := by
  exact Nat.mem_divisors.mpr ⟨D.val_dvd, ha⟩
theorem gcd_val_cofactor (D : UnitaryDivisor a) : Nat.gcd D.val D.cofactor = 1 :=
  D.coprime_val_cofactor
theorem factorization_eq_add (D : UnitaryDivisor a) (p : ℕ) :
    a.factorization p = D.val.factorization p + D.cofactor.factorization p := by
  calc a.factorization p = (D.val * D.cofactor).factorization p :=
         congrArg (fun z : ℕ ↦ z.factorization p) D.val_mul_cofactor
       _ = _ := Nat.factorization_mul_apply_of_coprime D.coprime_val_cofactor
end UnitaryDivisor

def UnitaryDivisor.ofCoprime (a d c : ℕ) (hpos : 0 < d) (h : a = d * c)
    (hc : Nat.Coprime d c) : UnitaryDivisor a := ⟨d, c, hpos, h, hc⟩
@[simp] theorem UnitaryDivisor.ofCoprime_val (a d c : ℕ) (hpos : 0 < d) (h : a = d * c)
    (hc : Nat.Coprime d c) : (UnitaryDivisor.ofCoprime a d c hpos h hc).val = d := rfl
@[simp] theorem UnitaryDivisor.ofCoprime_cofactor (a d c : ℕ) (hpos : 0 < d) (h : a = d * c)
    (hc : Nat.Coprime d c) : (UnitaryDivisor.ofCoprime a d c hpos h hc).cofactor = c := rfl

/-- Source condition for a positive divisor. At zero, its only witness is 1. -/
def IsUnitaryDivisor (a d : ℕ) : Prop := 0 < d ∧ d ∣ a ∧ Nat.Coprime d (a / d)

theorem isUnitaryDivisor_iff {a d : ℕ} (ha : a ≠ 0) :
    IsUnitaryDivisor a d ↔ d ∈ a.divisors ∧ Nat.Coprime d (a / d) := by
  constructor
  · rintro ⟨_, hd, hc⟩; exact ⟨Nat.mem_divisors.mpr ⟨hd, ha⟩, hc⟩
  · rintro ⟨hd, hc⟩
    exact ⟨Nat.pos_of_mem_divisors hd, (Nat.mem_divisors.mp hd).1, hc⟩

theorem IsUnitaryDivisor.of_mem {a : ℕ} (D : UnitaryDivisor a) : IsUnitaryDivisor a D.val :=
  ⟨D.val_pos, D.val_dvd, by simpa only [← D.cofactor_eq] using D.coprime_val_cofactor⟩

theorem IsUnitaryDivisor.exists_unitaryDivisor {a d : ℕ} (h : IsUnitaryDivisor a d) :
    ∃ D : UnitaryDivisor a, D.val = d := by
  exact ⟨⟨d, a / d, h.1, (Nat.mul_div_cancel' h.2.1).symm, h.2.2⟩, rfl⟩

noncomputable def unitaryDivisors (a : ℕ) : Finset ℕ := by
  classical
  exact if a = 0 then {1} else a.divisors.filter (IsUnitaryDivisor a)

theorem mem_unitaryDivisors (a d : ℕ) : d ∈ unitaryDivisors a ↔ IsUnitaryDivisor a d := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [unitaryDivisors, ↓reduceIte, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by decide, one_dvd _, by simp⟩
    · intro h; simpa using h.2.2
  · simp only [unitaryDivisors, if_neg ha, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.mem_divisors.mpr ⟨h.2.1, ha⟩, h⟩⟩

theorem UnitaryDivisor.val_mem_unitaryDivisors {a : ℕ} (D : UnitaryDivisor a) :
    D.val ∈ unitaryDivisors a := (mem_unitaryDivisors a D.val).mpr (IsUnitaryDivisor.of_mem D)

theorem one_mem_unitaryDivisors (a : ℕ) : 1 ∈ unitaryDivisors a := by
  rw [mem_unitaryDivisors]; exact ⟨by decide, one_dvd _, by simp⟩

theorem self_mem_unitaryDivisors (a : ℕ) (ha : a ≠ 0) : a ∈ unitaryDivisors a := by
  rw [mem_unitaryDivisors]
  refine ⟨Nat.pos_of_ne_zero ha, dvd_rfl, ?_⟩
  rw [Nat.div_self (Nat.pos_of_ne_zero ha)]
  exact Nat.coprime_one_right a

/-- A prime power has positive exponent in the source use of this phrase.
The zero exponent would make the valuation assertion false when p divides a. -/
theorem unitaryDivisor_prime_pow_iff {p k a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hk : 0 < k) :
    IsUnitaryDivisor a (p ^ k) ↔ p ^ k ∣ a ∧ k = a.factorization p := by
  constructor
  · rintro ⟨hpos, hd, hc⟩
    refine ⟨hd, ?_⟩
    have hn : ¬ p ∣ a / p ^ k :=
      hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hk _ _).mp hc)
    have hfac := Nat.factorization_mul_apply_of_coprime (p := p) hc
    rw [Nat.mul_div_cancel' hd, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hn, add_zero] at hfac
    exact hfac.symm
  · rintro ⟨hd, hkfac⟩
    refine ⟨pow_pos hp.pos _, hd, ?_⟩
    apply (Nat.coprime_pow_left_iff hk _ _).mpr
    apply hp.coprime_iff_not_dvd.mpr
    intro hq
    have hdiv : p ^ (k + 1) ∣ a := by
      have : p ^ k * p ∣ p ^ k * (a / p ^ k) := Nat.mul_dvd_mul_left _ hq
      simpa [pow_succ, Nat.mul_div_cancel' hd] using this
    apply Nat.pow_succ_factorization_not_dvd ha hp
    simpa only [← hkfac] using hdiv
end Nat
