/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_8

/-!
# Theorem 2.9.13: quadratic residues modulo `p ^ e` versus modulo `p`

Source (Shoup, printed as Theorem 2.30, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an
odd prime, `e` a positive integer, and `a` any integer. Then `a` is a quadratic residue modulo
`p ^ e` if and only if `a` is a quadratic residue modulo `p`.

Translation: the residue rings are `ZMod (p ^ e)` and `ZMod p`, and "is a quadratic residue
modulo `n`" is the source-facing predicate `ZMod.QuadraticResidue n a` of Proposition 2.8.1, whose
normal form is mathlib's `IsSquare (a : ZMod n)`. The proof uses `ZMod.euler_criterion_units`
(Theorem 2.9.4) and the unit-level square criterion of Theorem 2.9.8. Primality is carried as the
canonical instance `[Fact p.Prime]`; oddness `Odd p` and positivity `0 < e` are explicit hypotheses.

Both explicit hypotheses are mathematically necessary. Oddness fails at `p = 2`, `e ≥ 3`: `-1` is a
quadratic residue modulo `2` but not modulo `8`. Positivity fails at `e = 0`: the ring `ZMod 1` is
trivial, so every integer is a quadratic residue modulo `1`, whereas residues modulo `p` are not
all of `ℤ`. The theorem quantifies over an arbitrary integer `a`, including multiples of `p`.

The reduction map on units is mathlib's `ZMod.unitsMap (dvd_pow_self p he.ne')`; the companion
`primePow_iff_isSquare_unitsMap` records the square-reflection property of that map.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod

/-- Theorem 2.9.13: let `p` be an odd prime and `e` a positive integer. For every integer `a`,
`a` is a quadratic residue modulo `p ^ e` if and only if `a` is a quadratic residue modulo `p`.
The source bundle prints this result as Theorem 2.30. -/
theorem QuadraticResidue.primePow_iff_iff (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    (a : ℤ) : QuadraticResidue (p ^ e) a ↔ QuadraticResidue p a := by
      have hp : p.Prime := Fact.out
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      let hdiv : p ∣ p ^ e := dvd_pow_self p he.ne'
      let f := unitsMap hdiv
      have hf : Function.Surjective f := unitsMap_surjective hdiv
      have hfprod := f.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
          Nat.card_eq_fintype_card (α := (ZMod p)ˣ), Nat.card_eq_fintype_card (α := (ZMod (p ^ e))ˣ),
          card_units_eq_totient, card_units_eq_totient, Nat.totient_prime hp, Nat.totient_prime_pow hp he] at hfprod
      have hkcard : Nat.card f.ker = p ^ (e - 1) := by
        have hpTwo := hp.two_le
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hfprod
      have hkodd : Odd (Nat.card f.ker) := hkcard.symm ▸ hpodd.pow
      have hsq (u : (ZMod (p ^ e))ˣ) (hu : IsSquare (f u)) : IsSquare u := by
        obtain ⟨w, hw⟩ := hu
        obtain ⟨y, hy⟩ := hf w
        let z := u / (y * y)
        have hz : f z = 1 := by simp [z, map_div, map_mul, hy, hw]
        let k : f.ker := ⟨z, hz⟩
        obtain ⟨q, hq⟩ := hkodd
        have hk : k ^ (2*q+1) = 1 := by
          rw [← hq]
          exact pow_card_eq_one'
        have hksq : k = (k^(q+1)) * (k^(q+1)) := by
          rw [← pow_add, show q+1+(q+1) = 2*q+1+1 by omega, pow_succ, hk, one_mul]
        let t := (k^(q+1)).val
        have ht : z = t*t := congrArg Subtype.val hksq
        refine ⟨t*y, ?_⟩
        calc
          u = z*(y*y) := by simp [z, div_eq_mul_inv, mul_assoc]
          _ = (t*y)*(t*y) := by rw [ht] <;> ac_rfl
      have hunitSq (m : ℕ) (y : (ZMod m)ˣ) : IsSquare (y : ZMod m) ↔ IsSquare y := by
        constructor
        · rintro ⟨s, hs⟩
          have hv : IsUnit (s * s) := hs ▸ y.isUnit
          obtain ⟨t, ht⟩ := isUnit_mul_self_iff.mp hv
          exact ⟨t, Units.ext (by simpa only [Units.val_mul, ht] using hs)⟩
        · rintro ⟨t, ht⟩
          exact ⟨(t : ZMod m), congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) ht⟩
      have haunit (m : ℕ) (ha : Nat.Coprime a.natAbs m) : IsUnit (a : ZMod m) := by
        cases a with
        | ofNat n =>
          simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using (isUnit_iff_coprime n m).mpr ha
        | negSucc n =>
          rw [Int.cast_negSucc]
          exact ((isUnit_iff_coprime (n+1) m).mpr ha).neg
      rw [QuadraticResidue.iff_isSquare, QuadraticResidue.iff_isSquare]
      constructor
      · rintro ⟨ha, b, hb⟩
        have h := congrArg (castHom hdiv (ZMod p)) hb
        exact ⟨ha.of_dvd_right hdiv, castHom hdiv (ZMod p) b, by simpa only [map_intCast, map_mul] using h⟩
      · rintro ⟨ha, ha_sq⟩
        have hc := (Nat.coprime_pow_right_iff he a.natAbs p).mpr ha
        obtain ⟨u, hu⟩ := haunit _ hc
        have hcast : ((f u : (ZMod p)ˣ) : ZMod p) = (a : ZMod p) := by
          change castHom hdiv (ZMod p) (↑u) = _
          rw [hu, map_intCast]
        refine ⟨hc, ?_⟩
        rw [← hu]
        apply (hunitSq _ u).mpr
        apply hsq
        apply (hunitSq _ (f u)).mp
        rwa [hcast]

/-- Theorem 2.9.13, forward reduction: an integer `a` that is a quadratic residue modulo `p ^ e`
is a quadratic residue modulo `p`. -/
theorem QuadraticResidue.primePow_iff (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    {a : ℤ} (h : QuadraticResidue (p ^ e) a) : QuadraticResidue p a := by exact (QuadraticResidue.primePow_iff_iff p e hpodd he a).mp h

/-- Theorem 2.9.13, lifting direction: an integer `a` that is a quadratic residue modulo the odd
prime `p` is a quadratic residue modulo `p ^ e` for every positive exponent `e`. -/
theorem QuadraticResidue.primePow_iff_of_prime (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) (a : ℤ) : QuadraticResidue p a → QuadraticResidue (p ^ e) a := by exact (QuadraticResidue.primePow_iff_iff p e hpodd he a).mpr

/-- Theorem 2.9.13, unit-level canonical view: a unit `u` of `ZMod (p ^ e)` is a square if and only
if its reduction `ZMod.unitsMap (dvd_pow_self p he.ne') u` modulo the odd prime `p` is a square. -/
theorem QuadraticResidue.primePow_iff_isSquare_unitsMap (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) (u : (ZMod (p ^ e))ˣ) :
    IsSquare u ↔ IsSquare (unitsMap (dvd_pow_self p he.ne') u) := by
      have hunitSq (m : ℕ) (y : (ZMod m)ˣ) : IsSquare (y : ZMod m) ↔ IsSquare y := by
        constructor
        · rintro ⟨s, hs⟩
          have hv : IsUnit (s * s) := hs ▸ y.isUnit
          obtain ⟨t, ht⟩ := isUnit_mul_self_iff.mp hv
          exact ⟨t, Units.ext (by simpa only [Units.val_mul, ht] using hs)⟩
        · rintro ⟨t, ht⟩
          exact ⟨(t : ZMod m), congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) ht⟩
      have hp : p.Prime := Fact.out
      letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      have hu := val_coe_unit_coprime u
      let a : ℤ := Int.ofNat (u : ZMod (p ^ e)).val
      have ha : (a : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := by
        simpa [a] using natCast_zmod_val (u : ZMod (p ^ e))
      have hcop : Nat.Coprime a.natAbs (p^e) := by exact hu
      have hf : (a : ZMod p) = (unitsMap (dvd_pow_self p he.ne') u : ZMod p) := by
        change (a : ZMod p) = castHom (dvd_pow_self p he.ne') (ZMod p) (↑u)
        rw [← ha, map_intCast]
      have h := QuadraticResidue.primePow_iff_iff p e hpodd he a
      rw [QuadraticResidue.iff_isSquare, QuadraticResidue.iff_isSquare, ha, hf] at h
      constructor
      · intro hs
        exact (hunitSq _ _).mp ((h.mp ⟨hcop, (hunitSq _ _).mpr hs⟩).2)
      · intro hs
        exact (hunitSq _ _).mp ((h.mpr ⟨hcop.of_dvd_right (dvd_pow_self p he.ne'), (hunitSq _ _).mpr hs⟩).2)

end ZMod
