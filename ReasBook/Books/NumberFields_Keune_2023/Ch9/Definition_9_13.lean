/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_74_Conductor

@[expose] public section

noncomputable section

universe u

namespace IsCyclotomicExtension.Rat

def cyclotomicLevels (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K] : Set ℕ :=
  {m | 0 < m ∧ Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ)}

noncomputable def conductor (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K] : ℕ :=
  sInf (cyclotomicLevels K)

theorem conductor_def (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    conductor K = sInf (cyclotomicLevels K) := rfl

variable (N : ℕ) [NeZero N] (L : Type u) [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]

end IsCyclotomicExtension.Rat
