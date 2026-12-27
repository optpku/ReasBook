/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_49_FrobSet
public import NumberFields_Keune_2023.Ch15.Theorem_15_49_ArtinDensity
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Trivial
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Theorem 15.34 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField

universe u
open NFChebotarev Modulus.NFDensity NFChange IsDedekindDomain
open scoped nonZeroDivisors IsMulCommutative
set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

set_option maxHeartbeats 1500000 in
/-- In an abelian extension, every Frobenius element occurs with density 1/[L:K]. -/
theorem hasDirichletDensity_frobenius_eq [IsAbelianGalois K L] (σ : L ≃ₐ[K] L) :
    HasDirichletDensity K
      {p : Ideal (𝓞 K) | p.IsMaximal ∧ Algebra.IsUnramifiedIn (𝓞 L) p ∧
        ∃ q : Ideal (𝓞 L), q.IsMaximal ∧ q.LiesOver p ∧ (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧
            y - x ^ Ideal.absNorm p ∈ q)}
      (1 / (Module.finrank K L : ℝ)) := by
  rw [← frobSet_eq σ]
  obtain ⟨m,_,h⟩ := NFExist.ram_level K L
  refine away m (artin_density m h σ) (fun _ h => h.1) (fun _ h => h.1) ?_
  intro p hp hn
  let P : HeightOneSpectrum (𝓞 K) := ⟨p,hp.isPrime,NeZero.ne p⟩
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p :=
    Classical.byContradiction fun hf => hn (h.1.1 P hf)
  let I : (Ideal (𝓞 K))⁰ := ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr (NeZero.ne p)⟩
  constructor
  · rintro ⟨_,Q,hQ,_,hσ⟩
    obtain rfl : Q = I := Subtype.ext hQ
    obtain ⟨q,hq,hqp⟩ := CyclicCount.above_exists K L p
    refine ⟨hp,hu,q,hq,hqp,?_⟩
    rw [← hσ]
    exact prime_frob hu q
  · rintro ⟨_,_,q,hq,hqp,hσ⟩
    letI : Algebra.IsUnramifiedAt (𝓞 K) q := hu q hq.isPrime hqp
    exact ⟨hp,I,rfl,outside m p hp hn,frob_unique (prime_frob hu q) hσ⟩

end NumberField
