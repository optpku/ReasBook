/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_10
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Theorem 2.9.6: product of two quadratic nonresidues

Source (Shoup, printed as `Theorem 2.23` in §2.8.1): let `p` be an odd prime and
`α, β ∈ Z_p^*`. If `α ∉ (Z_p^*)^2` and `β ∉ (Z_p^*)^2`, then `αβ ∈ (Z_p^*)^2`.

The item is labeled `Theorem 2.9.6` while the source body prints `Theorem 2.23`; both numbers are
recorded here. The source OCR renders the two hypotheses ambiguously; the proof (Euler's criterion,
both exponents `(p - 1) / 2` equal `-1`) and the surrounding rule table establish the
nonresidue × nonresidue `⟹` residue reading encoded below.

Translation dictionary: the residue ring `Z_p` is `ZMod p`, its unit group `Z_p^*` is
`(ZMod p)ˣ`, and the square set `(Z_p^*)^2` is `IsSquare` on the unit group (equivalently the
project owner `ZMod.Units.mthPowers p 2`). The main statement does not carry `Odd p`: the general
fact `IsSquare.mul` needs only a commutative semigroup (and `(ZMod p)ˣ` is a commutative group for
every `p`), so oddness is mathematically redundant here; `p = 2` makes both hypotheses vacuous.
The integer-representative reading is provided by `ZMod.QuadraticResidue` together with
coprimality to `p` (the source condition `α ∈ Z_p^*`).
-/

public section

namespace ZMod

/-- Theorem 2.9.6 (printed as Theorem 2.23 in the source): for a prime `p`, if units
`α, β ∈ (ZMod p)ˣ` are both not squares in `Z_p^*`, their product `α * β` is a square. -/
theorem isSquare_mul_of_not_isSquare (p : ℕ) [Fact p.Prime] {α β : (ZMod p)ˣ}
    (hα : ¬ IsSquare α) (hβ : ¬ IsSquare β) : IsSquare (α * β) :=
  by
    have iffPower (u : (ZMod p)ˣ) : IsSquare u ↔ u ^ (p / 2) = 1 := by
      rw [isSquare_iff_exists_mul_self]
      have aux : (∃ y : (ZMod p)ˣ, u = y * y) ↔ ∃ y : (ZMod p)ˣ, y ^ 2 = u := by
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, by simpa only [pow_two] using hy.symm⟩
        · rintro ⟨y, hy⟩
          exact ⟨y, by simpa only [pow_two] using hy.symm⟩
      exact aux.trans (ZMod.euler_criterion_units p u)
    have negPower (u : (ZMod p)ˣ) (hu : ¬ IsSquare u) : (u : ZMod p) ^ (p / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one p (Units.ne_zero u) with h | h
      · have he : u ^ (p / 2) = 1 := by
          apply Units.ext
          simpa using h
        exact (hu ((iffPower u).mpr he)).elim
      · exact h
    apply (iffPower (α * β)).mpr
    apply Units.ext
    change ((α : ZMod p) * (β : ZMod p)) ^ (p / 2) = 1
    rw [mul_pow, negPower α hα, negPower β hβ]
    simp

/-- Bridge for Theorem 2.9.6: the literal set reading in terms of `(Z_p^*)^2`, namely
`α, β ∉ ZMod.Units.mthPowers p 2` implies `α * β ∈ ZMod.Units.mthPowers p 2`. -/
theorem isSquare_mul_of_not_mem_mthPowers (p : ℕ) [Fact p.Prime] {α β : (ZMod p)ˣ}
    (hα : α ∉ ZMod.Units.mthPowers p 2) (hβ : β ∉ ZMod.Units.mthPowers p 2) :
    α * β ∈ ZMod.Units.mthPowers p 2 :=
  by
    have hm (u : (ZMod p)ˣ) : u ∈ ZMod.Units.mthPowers p 2 ↔ IsSquare u := by
      change (∃ y : (ZMod p)ˣ, y ^ (2 : ℤ) = u) ↔ _
      rw [isSquare_iff_exists_mul_self]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, by simpa only [zpow_ofNat, pow_two] using hy.symm⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, by simpa only [zpow_ofNat, pow_two] using hy.symm⟩
    exact (hm _).mpr (isSquare_mul_of_not_isSquare p
      (fun h ↦ hα ((hm _).mpr h)) (fun h ↦ hβ ((hm _).mpr h)))

/-- Bridge for Theorem 2.9.6: integer-representative reading. For a prime `p`, if the integers
`a` and `b` are coprime to `p` (so their classes lie in `Z_p^*`) and are not quadratic residues
modulo `p`, then `a * b` is a quadratic residue modulo `p`. -/
theorem quadraticResidue_mul_of_not_quadraticResidue (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (ha : ¬ ZMod.QuadraticResidue p a) (hb : ¬ ZMod.QuadraticResidue p b)
    (hca : a.natAbs.Coprime p) (hcb : b.natAbs.Coprime p) :
    ZMod.QuadraticResidue p (a * b) :=
  by
    apply ZMod.QuadraticResidue.iff_isSquare.mpr
    refine ⟨by simpa only [Int.natAbs_mul] using hca.mul_left hcb, ?_⟩
    have hna : ¬ IsSquare (a : ZMod p) := fun h ↦ ha (ZMod.QuadraticResidue.iff_isSquare.mpr ⟨hca, h⟩)
    have hnb : ¬ IsSquare (b : ZMod p) := fun h ↦ hb (ZMod.QuadraticResidue.iff_isSquare.mpr ⟨hcb, h⟩)
    have hp : Nat.Prime p := Fact.out
    have nonzero (z : ℤ) (hz : z.natAbs.Coprime p) : (z : ZMod p) ≠ 0 := by
      intro hzero
      exact (hp.coprime_iff_not_dvd.mp hz.symm) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero))
    apply (legendreSym.eq_one_iff p (a := a * b) (by simpa only [Int.cast_mul] using mul_ne_zero (nonzero a hca) (nonzero b hcb))).mp
    rw [legendreSym.mul, (legendreSym.eq_neg_one_iff p).mpr hna, (legendreSym.eq_neg_one_iff p).mpr hnb]
    decide

end ZMod

end

-- Canonical anchors
#check @IsSquare.mul
#check @ZMod.euler_criterion_units
#check @ZMod.Units.mem_mthPowers
#check @ZMod.mem_mthPowers_two_iff_isSquare
#check @ZMod.QuadraticResidue.iff_isSquare
#check @ZMod.isSquare_mul_of_not_isSquare
#check @ZMod.isSquare_mul_of_not_mem_mthPowers
#check @ZMod.quadraticResidue_mul_of_not_quadraticResidue
