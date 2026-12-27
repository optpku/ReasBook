/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_46_Disjoint
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import NumberFields_Keune_2023.Ch14.Lemma_14_45
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Lemma 14.15 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

namespace NumberField

universe u
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2200000 in
/-- Infinitely many odd primes have a power q for which L and K(ζ_q) meet
only in K. The order of N(p) modulo q is the order of the Frobenius at p
in the cyclotomic extension, and is divisible by [L:K]. -/
theorem infinite_auxiliary_cyclotomic_primePowers {K L : Type u}
    [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (p : HeightOneSpectrum (𝓞 K)) :
    Set.Infinite {ℓ : ℕ | ℓ.Prime ∧ Odd ℓ ∧
      ∃ (a : ℕ) (ζ : AlgebraicClosure L), 0 < a ∧ IsPrimitiveRoot ζ (ℓ ^ a) ∧
        ¬ p.asIdeal ∣ Ideal.span {(ℓ ^ a : 𝓞 K)} ∧
        Module.finrank K L ∣ orderOf (Ideal.absNorm p.asIdeal : ZMod (ℓ ^ a)) ∧
        IntermediateField.adjoin K {ζ} ⊓
          (IsScalarTower.toAlgHom K L (AlgebraicClosure L)).fieldRange = ⊥} := by
  classical
  have hn : 2 ≤ p.asIdeal.absNorm := by
    have hp : 0 < p.asIdeal.absNorm := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot)
    have h1 : p.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
    omega
  have hs := ZMod.exists_pow_oddPrime_dvd_orderOf p.asIdeal.absNorm (Module.finrank K L) hn
    Module.finrank_pos
  let Ω := AlgebraicClosure L
  letI : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ L Ω
  letI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  let g := IsScalarTower.toAlgHom K L Ω
  let E := g.fieldRange
  letI : FiniteDimensional K E := g.toLinearMap.finiteDimensional_range
  have hi (l : ℕ) (hl : l.Prime ∧ Odd l ∧
      ∃ a : ℕ, 0 < a ∧ p.asIdeal.absNorm.Coprime (l ^ a) ∧
        Module.finrank K L ∣ orderOf (p.asIdeal.absNorm : ZMod (l ^ a))) :
      ∃ (a : ℕ) (x : Ω), 0 < a ∧ IsPrimitiveRoot x (l ^ a) ∧
        ¬ p.asIdeal ∣ Ideal.span {(l ^ a : 𝓞 K)} ∧
        Module.finrank K L ∣ orderOf (p.asIdeal.absNorm : ZMod (l ^ a)) := by
    obtain ⟨hl,_,a,ha,hc,hd⟩ := hl
    letI : NeZero (l ^ a) := ⟨pow_ne_zero _ hl.ne_zero⟩
    obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ a)
    refine ⟨a,x,ha,hx,?_,hd⟩
    intro h
    have h' := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h)
    rw [← Nat.cast_pow,Ideal.absNorm_span_natCast] at h'
    have he := Nat.eq_one_of_dvd_coprimes (hc.pow_right (Module.finrank ℤ (𝓞 K))) (dvd_refl _) h'
    omega
  choose! a z ha hz hnp hd using hi
  let F := E.restrictScalars ℚ
  letI : FiniteDimensional ℚ F := Module.Finite.trans K E
  letI : Finite (IntermediateField ℚ F) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ F (Field.exists_primitive_element ℚ F)
  let f (l : ℕ) := (IntermediateField.adjoin ℚ {z l}).comap F.val
  intro ht
  obtain ⟨l,hl,r,hr,hne,he⟩ := (hs.sdiff ht).exists_ne_map_eq_of_mapsTo
    (f := f) (fun _ _ => Set.mem_univ _) (Set.finite_univ)
  have hl' := hl.1
  have hr' := hr.1
  letI : NeZero (l ^ a l) := ⟨pow_ne_zero _ hl'.1.ne_zero⟩
  letI : NeZero (r ^ a r) := ⟨pow_ne_zero _ hr'.1.ne_zero⟩
  have hsep := NFAuxiliary.separate (hz l hl') (hz r hr')
    (Nat.coprime_pow_primes _ _ hl'.1 hr'.1 hne)
  have hb : IntermediateField.adjoin ℚ {z l} ⊓ F = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (show IntermediateField.adjoin ℚ {z l} ⊓ IntermediateField.adjoin ℚ {z r} ≤ ⊥
      from hsep.le)
    have h : (⟨x,hx.2⟩ : F) ∈ f l := hx.1
    rw [he] at h
    exact ⟨hx.1,h⟩
  exact hl.2 ⟨hl'.1,hl'.2.1,a l,z l,ha l hl',hz l hl',hnp l hl',hd l hl',
    NFAuxiliary.lift_disjoint E (hz l hl') hb⟩

end NumberField
