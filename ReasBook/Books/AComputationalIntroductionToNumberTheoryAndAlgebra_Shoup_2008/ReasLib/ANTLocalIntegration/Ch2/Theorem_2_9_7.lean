/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Theorem 2.9.7: the square roots of `1` modulo `p ^ e` are exactly `± 1`

Source (Shoup, printed as Theorem 2.24, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an
odd prime, let `e` be a positive integer, and let `β ∈ Z_{p^e}`. Then `β ^ 2 = 1` if and only if
`β = ± 1`.

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; `β ^ 2 = 1` is `β ^ 2 = 1`; and the source's `β = ± 1` is the
disjunction `β = 1 ∨ β = -1`. Primality is carried as the canonical instance `[Fact p.Prime]`;
oddness `Odd p` and positivity `0 < e` are explicit source hypotheses rather than typeclass data.

The prime case of this mathematics (`p` prime instead of `p ^ e`) is the source item Theorem 2.9.5.
Over a domain the general biconditional `a ^ 2 = 1 ↔ a = 1 ∨ a = -1` is owned by mathlib as
`sq_eq_one_iff` (gated by `[Ring R] [NoZeroDivisors R]`), but `ZMod (p ^ e)` is not a domain for
`e ≥ 1`, so that owner does not apply and the source case is stated here directly, over the
residue ring and over its unit group.
-/

public section

namespace ZMod

/-- Theorem 2.9.7 (1): let `p` be an odd prime and `e` a positive integer. A unit
`β ∈ (ZMod (p ^ e))ˣ` satisfies `β ^ 2 = 1` if and only if `β = 1 ∨ β = -1`, the source's
`β = ± 1`. This is the unit-group reading of the source criterion. -/
theorem sq_eq_one_iff_prime_pow_units (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    (β : (ZMod (p ^ e))ˣ) :
    β ^ 2 = 1 ↔ β = 1 ∨ β = -1 :=
  by
    have hp : Nat.Prime p := Fact.out
    letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    constructor
    · intro h
      let b : ℤ := (β : ZMod (p ^ e)).val
      have hb : (b : ZMod (p ^ e)) = (β : ZMod (p ^ e)) := by
        dsimp [b]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hs : (b : ZMod (p ^ e)) ^ 2 = 1 := by
        rw [hb]
        simpa using congrArg (fun u : (ZMod (p ^ e))ˣ ↦ (u : ZMod (p ^ e))) h
      have hprod : ((p ^ e : ℕ) : ℤ) ∣ (b - 1) * (b + 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        calc
          ((b : ZMod (p ^ e)) - 1) * ((b : ZMod (p ^ e)) + 1) = (b : ZMod (p ^ e)) ^ 2 - 1 := by ring
          _ = 0 := by rw [hs, sub_self]
      have hnat : p ^ e ∣ (b - 1).natAbs * (b + 1).natAbs := by
        simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp hprod
      have hnot : ¬ (p ∣ (b - 1).natAbs ∧ p ∣ (b + 1).natAbs) := by
        rintro ⟨h₁, h₂⟩
        have hd := dvd_sub (Int.natCast_dvd.mpr h₂) (Int.natCast_dvd.mpr h₁)
        have eq : (b + 1) - (b - 1) = (2 : ℤ) := by ring
        rw [eq] at hd
        have hp2 : p ∣ 2 := by exact_mod_cast hd
        have hpEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        obtain ⟨z, hz⟩ := hpodd
        omega
      by_cases h₁ : p ∣ (b - 1).natAbs
      · have hc : (p ^ e).Coprime (b + 1).natAbs :=
          (hp.coprime_iff_not_dvd.mpr (fun h₂ ↦ hnot ⟨h₁, h₂⟩)).pow_left _
        have hd := hc.dvd_of_dvd_mul_right hnat
        have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 1) (p ^ e)).mpr (Int.natCast_dvd.mpr hd)
        left
        apply Units.ext
        simpa only [Int.cast_sub, Int.cast_one, hb, sub_eq_zero, Units.val_one] using hm
      · have hc : (p ^ e).Coprime (b - 1).natAbs := (hp.coprime_iff_not_dvd.mpr h₁).pow_left _
        have hd := hc.dvd_of_dvd_mul_left hnat
        have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd (b + 1) (p ^ e)).mpr (Int.natCast_dvd.mpr hd)
        right
        apply Units.ext
        simpa only [Int.cast_add, Int.cast_one, hb, eq_neg_iff_add_eq_zero, Units.val_neg, Units.val_one] using hm
    · rintro (rfl | rfl)
      · exact one_pow _
      · simp

/-- Theorem 2.9.7 (2): let `p` be an odd prime and `e` a positive integer. A residue
`β ∈ ZMod (p ^ e)` satisfies `β ^ 2 = 1` if and only if `β = 1 ∨ β = -1`. This is the
source-literal residue-ring clause of the criterion. -/
theorem sq_eq_one_iff_prime_pow (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    (β : ZMod (p ^ e)) :
    β ^ 2 = 1 ↔ β = 1 ∨ β = -1 :=
  by
    constructor
    · intro h
      have hh : β * β = 1 := by simpa only [pow_two] using h
      let u : (ZMod (p ^ e))ˣ := ⟨β, β, hh, hh⟩
      have hu : u ^ 2 = 1 := Units.ext (by simpa [u] using h)
      rcases (sq_eq_one_iff_prime_pow_units p e hpodd he u).mp hu with hu | hu
      · left
        exact congrArg (fun u : (ZMod (p ^ e))ˣ ↦ (u : ZMod (p ^ e))) hu
      · right
        exact congrArg (fun u : (ZMod (p ^ e))ˣ ↦ (u : ZMod (p ^ e))) hu
    · rintro (rfl | rfl)
      · exact one_pow _
      · simp

/-- Value-level bridge for Theorem 2.9.7 recovering the source's integer-congruence reading: if an
odd prime `p`, a positive integer `e`, and a residue `β ∈ ZMod (p ^ e)` satisfy `β ^ 2 = 1`, then
the representative `β.val` is `1` or `p ^ e - 1`, i.e. `b ^ 2 ≡ 1 (mod p ^ e)` forces
`b ≡ ± 1 (mod p ^ e)`. -/
theorem val_eq_one_or_val_eq_primePow_sub_one_of_sq_eq_one (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) {β : ZMod (p ^ e)} (h : β ^ 2 = 1) :
    β.val = 1 ∨ β.val = p ^ e - 1 :=
  by
    have hp : Nat.Prime p := Fact.out
    have hlt : 1 < p ^ e := one_lt_pow' hp.one_lt he.ne'
    rcases (sq_eq_one_iff_prime_pow p e hpodd he β).mp h with rfl | rfl
    · left
      exact val_one'' (ne_of_gt hlt)
    · right
      have heq : (p ^ e - 1) + 1 = p ^ e := by omega
      rw [← heq]
      simpa using (val_neg_one (p ^ e - 1))

end ZMod

end

-- Canonical anchors for this item (the domain-level owner and the residue-ring facts that make
-- `1 ≠ -1` modulo an odd prime power): pure reuse, not new declarations.
#check @sq_eq_one_iff
#check @ZMod.ne_neg_self
#check @ZMod.val_neg_one
