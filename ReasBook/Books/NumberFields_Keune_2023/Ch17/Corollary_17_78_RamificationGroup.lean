/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

noncomputable section

universe u

namespace NumberField.Ramification

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

noncomputable def primeRamificationGroupAt (q : Ideal (𝓞 L)) (i : ℤ) : Subgroup Gal(L/K) :=
  (q ^ (i + 1).toNat).inertia Gal(L/K)

omit [NumberField K] [IsGalois K L] in
/-- Defining equation of the global ramification group: `V_{K,i}(𝔮)` is the inertia subgroup of
`𝔮 ^ (i + 1)` in `Gal(L/K)`, recorded so that later items can rewrite `primeRamificationGroupAt`
without unfolding it. -/
theorem primeRamificationGroupAt_def (q : Ideal (𝓞 L)) (i : ℤ) :
    primeRamificationGroupAt q i = (q ^ (i + 1).toNat).inertia Gal(L/K) :=
  rfl

/-- Membership criterion for the global ramification group: `σ ∈ V_{K,i}(𝔮)` if and only if
`σ x - x ∈ 𝔮 ^ (i + 1)` for every `x : 𝓞 L`, i.e. `σ` acts trivially on `𝓞 L / 𝔮 ^ (i + 1)`.
This is `AddSubgroup.mem_inertia` for the ideal `𝔮 ^ (i + 1)`. -/
theorem mem_primeRamificationGroupAt_iff (q : Ideal (𝓞 L)) (i : ℤ) (σ : Gal(L/K)) :
    σ ∈ primeRamificationGroupAt q i ↔ ∀ x : 𝓞 L, σ • x - x ∈ q ^ (i + 1).toNat := Iff.rfl

/-- At index `0` the ramification group is the inertia group of `𝔮`: `V_{K,0}(𝔮) = I(𝔮)`, the
decomposition subgroup of `𝔮` acting trivially on `𝓞 L / 𝔮`. -/
theorem primeRamificationGroupAt_zero (q : Ideal (𝓞 L)) :
    primeRamificationGroupAt q 0 = q.inertia Gal(L/K) := by
  simp [primeRamificationGroupAt]

/-- The global ramification groups are nested: `V_{K,j}(𝔮) ≤ V_{K,i}(𝔮)` for `i ≤ j`, since
`𝔮 ^ (j + 1) ≤ 𝔮 ^ (i + 1)` and `Ideal.inertia` is antitone in the ideal. -/
theorem primeRamificationGroupAt_antitone (q : Ideal (𝓞 L)) :
    Antitone (primeRamificationGroupAt (K := K) (L := L) q) := by
  intro i j hij σ hσ
  apply (mem_primeRamificationGroupAt_iff q i σ).2
  intro x
  exact Ideal.pow_le_pow_right (by omega) ((mem_primeRamificationGroupAt_iff q j σ).1 hσ x)

end NumberField.Ramification
