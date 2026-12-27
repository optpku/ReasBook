/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Asymptotics.Lemmas

open Filter
open scoped Asymptotics Topology

universe u

namespace Asymptotics

@[expose] public def IsBoundedDifferenceNear (l : Filter α) (f g : α → ℂ) : Prop :=
  (f - g) =O[l] (fun _ ↦ (1 : ℂ))

scoped notation:50 f " ∼[" l "] " g:51 => Asymptotics.IsBoundedDifferenceNear l f g

public theorem isBoundedDifferenceNear_iff {l : Filter α} {f g : α → ℂ} :
    f ∼[l] g ↔ ∃ C : ℝ, ∀ᶠ s in l, ‖f s - g s‖ ≤ C := by
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp [Complex.norm_def]
  simp [IsBoundedDifferenceNear, isBigO_iff, Pi.sub_apply, h1]

end Asymptotics
