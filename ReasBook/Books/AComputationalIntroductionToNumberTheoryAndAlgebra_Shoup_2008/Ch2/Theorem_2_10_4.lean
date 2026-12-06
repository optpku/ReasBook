/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Algebra.Ring.Parity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_5

/-!
# Theorem 2.10.4: Fermat's two squares theorem

Source (Shoup, §2.8.4, Theorem 2.34): for an odd prime `p`, one has `p = r ^ 2 + t ^ 2` for some
`r, t : ℤ` if and only if `p ≡ 1 (mod 4)`.

The labeled entry below is the source-facing theorem in the source's integer-witness form and
literal congruence wording `(p : ℤ) ≡ 1 [ZMOD 4]`. The canonical mathlib witness layer
`∃ r t : ℕ, r ^ 2 + t ^ 2 = p`, used by `Nat.Prime.sq_add_sq`, is kept as a `private` bridge inside
the proof section rather than as a second public owner. The residue conversion between `p % 4 = 1`
and the hypothesis `p % 4 ≠ 3` of `Nat.Prime.sq_add_sq` is the existing project bridge
`ZMod.mod_four_ne_three_of_mod_four_eq_one`.
-/

public section

namespace Ch2.Theorem_2_10_4

private lemma nat_witness_iff (p : ℕ) (hp : Nat.Prime p) (hpodd : Odd p) :
    (∃ r t : ℕ, r ^ 2 + t ^ 2 = p) ↔ p % 4 = 1 :=
  by
    constructor
    · rintro ⟨r, t, h⟩
      have hs (v : ℕ) : v ^ 2 % 4 = 0 ∨ v ^ 2 % 4 = 1 := by
        rw [pow_two, Nat.mul_mod]
        have hm : v % 4 < 4 := Nat.mod_lt v (by decide)
        interval_cases hv : v % 4 <;> decide
      have hrt := congrArg (fun z : ℕ => z % 4) h
      change (r ^ 2 + t ^ 2) % 4 = p % 4 at hrt
      rw [Nat.add_mod] at hrt
      have hodd := Nat.odd_iff.mp hpodd
      have hmod : p % 4 % 2 = p % 2 := Nat.mod_mod_of_dvd _ (by decide)
      rcases hs r with hr | hr <;> rcases hs t with ht | ht <;> simp [hr, ht] at hrt <;> omega
    · intro h
      letI : Fact p.Prime := ⟨hp⟩
      exact Nat.Prime.sq_add_sq (by simpa only [h] using (by decide : (1 : ℕ) ≠ 3))

/-- Theorem 2.10.4 (Fermat's two squares theorem, Shoup Theorem 2.34): for an odd prime `p`,
`p = r ^ 2 + t ^ 2` for some integers `r, t` if and only if `p ≡ 1 (mod 4)`. -/
theorem prime_eq_sq_add_sq_iff_modFourEqOne (p : ℕ) (hp : Nat.Prime p) (hpodd : Odd p) :
    (∃ r t : ℤ, (p : ℤ) = r ^ 2 + t ^ 2) ↔ (p : ℤ) ≡ 1 [ZMOD 4] :=
  by
    constructor
    · rintro ⟨r, t, h⟩
      have hs (z : ℤ) : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by
        rw [pow_two, pow_two, ← Int.natCast_mul]
        exact Int.natAbs_mul_self
      have hnat : r.natAbs ^ 2 + t.natAbs ^ 2 = p := by
        exact_mod_cast (show (r.natAbs : ℤ) ^ 2 + (t.natAbs : ℤ) ^ 2 = (p : ℤ) by
          rw [hs, hs]
          exact h.symm)
      have hm := (nat_witness_iff p hp hpodd).mp ⟨_, _, hnat⟩
      change (p : ℤ) % 4 = 1
      exact_mod_cast hm
    · intro h
      change (p : ℤ) % 4 = 1 at h
      have hm : p % 4 = 1 := by exact_mod_cast h
      obtain ⟨r, t, hrt⟩ := (nat_witness_iff p hp hpodd).mpr hm
      exact ⟨(r : ℤ), (t : ℤ), by exact_mod_cast hrt.symm⟩

end Ch2.Theorem_2_10_4
