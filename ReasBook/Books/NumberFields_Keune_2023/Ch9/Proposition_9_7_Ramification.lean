/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Unramified.Locus
public import NumberFields_Keune_2023.Ch3.Exercise_3_66_Ramification
public import NumberFields_Keune_2023.Ch9.Lemma_9_6_Ramification

@[expose] public section

noncomputable section

universe u

namespace NumberField

def OnlyTwoRamifiesIn (K : Type u) [Field K] [NumberField K] : Prop :=
  CountNotUnramifiedIn K ∧ Ramifies 2 K

/-- The unfolding of `NumberField.OnlyTwoRamifiesIn`: all primes other than `2` are unramified and
`2` ramifies. -/
theorem onlyTwoRamifiesIn_iff (K : Type u) [Field K] [NumberField K] :
    OnlyTwoRamifiesIn K ↔ CountNotUnramifiedIn K ∧ Ramifies 2 K :=
  Iff.rfl

/-- The odd-prime clause of `NumberField.OnlyTwoRamifiesIn`: every prime `p ≠ 2` is unramified. -/
theorem onlyTwoRamifiesIn.countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    (h : OnlyTwoRamifiesIn K) : CountNotUnramifiedIn K :=
  h.1

/-- The positive clause of `NumberField.OnlyTwoRamifiesIn`: `2` ramifies. -/
theorem onlyTwoRamifiesIn.ramifies_two (K : Type u) [Field K] [NumberField K]
    (h : OnlyTwoRamifiesIn K) : Ramifies 2 K :=
  h.2

/-- `K` is a real abelian number field of degree `2 ^ r`: it is abelian Galois over `ℚ`, totally
real, and `Module.finrank ℚ K = 2 ^ r`. -/
def IsRealAbelianOfDegree (K : Type u) [Field K] [NumberField K] (r : ℕ) : Prop :=
  IsAbelianGalois ℚ K ∧ IsTotallyReal K ∧ Module.finrank ℚ K = 2 ^ r

/-- The unfolding of `NumberField.IsRealAbelianOfDegree` into abelianness, total reality and the
degree condition. -/
theorem isRealAbelianOfDegree_iff (K : Type u) [Field K] [NumberField K] (r : ℕ) :
    IsRealAbelianOfDegree K r ↔
      IsAbelianGalois ℚ K ∧ IsTotallyReal K ∧ Module.finrank ℚ K = 2 ^ r :=
  Iff.rfl

/-- Projection: a real abelian field of degree `2 ^ r` is abelian Galois over `ℚ`. -/
theorem isRealAbelianOfDegree.isAbelian (K : Type u) [Field K] [NumberField K] (r : ℕ)
    (h : IsRealAbelianOfDegree K r) : IsAbelianGalois ℚ K :=
  h.1

/-- Projection: a real abelian field of degree `2 ^ r` is totally real. -/
theorem isRealAbelianOfDegree.isTotallyReal (K : Type u) [Field K] [NumberField K] (r : ℕ)
    (h : IsRealAbelianOfDegree K r) : IsTotallyReal K :=
  h.2.1

/-- Projection: a real abelian field of degree `2 ^ r` has `Module.finrank ℚ K = 2 ^ r`. -/
theorem isRealAbelianOfDegree.finrank (K : Type u) [Field K] [NumberField K] (r : ℕ)
    (h : IsRealAbelianOfDegree K r) : Module.finrank ℚ K = 2 ^ r :=
  h.2.2

theorem exists_finset_span_unramifiedIn (K : Type u) [Field K] [NumberField K] :
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
  by
    refine ⟨(discr K).natAbs.primeFactors, ?_⟩
    intro p hp hnot
    apply (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp
    intro hd
    apply hnot
    apply Nat.mem_primeFactors.mpr
    exact ⟨hp, by exact_mod_cast (Int.dvd_natAbs.mpr hd), Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩

/-- A prime `p` ramifies in `K` only if `p` divides the nonzero discriminant of `K`. -/
theorem ramifies_dvd_discr (K : Type u) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (h : Ramifies p K) : (p : ℤ) ∣ discr K :=
  by
    letI : Fact p.Prime := ⟨hp⟩
    exact Classical.byContradiction fun hn =>
      (ramifies_iff_not_isUnramifiedIn p K).mp h
        ((not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hn)

end NumberField

end
