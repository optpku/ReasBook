/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Finite
public import NumberFields_Keune_2023.Ch13.Proposition_13_104_Conductor
public import NumberFields_Keune_2023.Ch13.Proposition_13_99_PrimeValue
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

open scoped NumberField

namespace NumberField

universe u

/-- A finite prime at which every character of an abelian extension is
trivial splits completely in the extension. Evaluation is at the
individual character conductor. -/
theorem splitsCompletely_of_dirichletCharKernel_trivialAtPrime
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (m : Modulus K) (hm : m.IsRepresentableModulo L) (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ χ ∈ Modulus.DirichletChar.conormKernel m L,
      (Modulus.primitiveCharacter χ).IsTrivialAtPrime p) :
    Ideal.SplitsCompletely p (⊤ : IntermediateField K L) := by
  classical
  have hp : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField K)
  rw [Ideal.splitsCompletely_def,Ideal.primesOver_split_iff_stabilizer_le_fixingSubgroup
    (S := 𝓞 L) hp]
  intro P hP
  letI := hP.1
  letI := hP.2
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  rw [NFSplit.finite_full m hm p h P]
  exact bot_le

end NumberField
