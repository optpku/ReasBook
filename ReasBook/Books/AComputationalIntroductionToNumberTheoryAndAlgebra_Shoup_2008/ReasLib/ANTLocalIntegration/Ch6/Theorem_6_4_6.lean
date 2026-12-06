/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Theorem 6.4.6: the induced homomorphism on a quotient by a subgroup of the kernel

Shoup, Theorem 6.24 (labelled Theorem 6.4.6 here), §6.4 *Group homomorphisms and
isomorphisms*. Let `ρ : G →* G'` be a group homomorphism and let `H ≤ G` be a subgroup
contained in `ρ.ker`. Then `[a]_H ↦ ρ a` defines a group homomorphism `ρ̄ : G ⧸ H →* G'`;
its image is `ρ.range`, and it is injective exactly when `H = ρ.ker`.

The Lean formalization reuses mathlib's canonical owner `QuotientGroup.lift` for the
induced map and its value formula, and states the source's image and injectivity clauses
as atomic entries.
Normality of `H` is exposed as an explicit assumption, since `G ⧸ H` is only the source
object when `H` is normal in the (possibly nonabelian) group `G`.
-/

public section

universe u v

namespace Ch6

variable {G : Type u} {G' : Type v} [Group G] [Group G']

/-- **Theorem 6.4.6 (1)**. For a group homomorphism `ρ : G →* G'` and a normal subgroup
`H ≤ G` with `H ≤ ρ.ker`, the rule `[a]_H ↦ ρ a` defines a group homomorphism
`ρ̄ : G ⧸ H →* G'`. This is explicit data, namely `QuotientGroup.lift H ρ h`. -/
noncomputable def theorem_6_4_6_lift (ρ : G →* G') (H : Subgroup G) [H.Normal]
    (h : H ≤ ρ.ker) : G ⧸ H →* G' :=
  QuotientGroup.lift H ρ h

/-- **Theorem 6.4.6 (2)**. On the coset `[a]_H` the induced homomorphism `ρ̄` takes the value
`ρ a`. -/
theorem theorem_6_4_6_lift_mk (ρ : G →* G') (H : Subgroup G) [H.Normal]
    (h : H ≤ ρ.ker) (a : G) :
    theorem_6_4_6_lift ρ H h (QuotientGroup.mk a) = ρ a :=
  QuotientGroup.lift_mk H h a

/-- **Theorem 6.4.6 (3)**. The image of the induced homomorphism `ρ̄ : G ⧸ H →* G'` equals the
image `ρ.range` of `ρ`. -/
theorem theorem_6_4_6_range (ρ : G →* G') (H : Subgroup G) [H.Normal]
    (h : H ≤ ρ.ker) :
    (theorem_6_4_6_lift ρ H h).range = ρ.range :=
  by
    change (QuotientGroup.lift H ρ h).range = ρ.range
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H x
      exact ⟨a, (QuotientGroup.lift_mk' H h a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨QuotientGroup.mk' H a, QuotientGroup.lift_mk' H h a⟩

/-- **Theorem 6.4.6 (4)**. The induced homomorphism `ρ̄ : G ⧸ H →* G'` is injective if and
only if `H = ρ.ker`. -/
theorem theorem_6_4_6_injective_iff (ρ : G →* G') (H : Subgroup G) [H.Normal]
    (h : H ≤ ρ.ker) :
    Function.Injective (theorem_6_4_6_lift ρ H h) ↔ H = ρ.ker :=
  QuotientGroup.injective_lift_iff H ρ h

/-- Companion to Theorem 6.4.6 (4): using `h : H ≤ ρ.ker`, injectivity of `ρ̄` is
equivalent to the reverse inclusion `ρ.ker ≤ H`. -/
theorem theorem_6_4_6_injective_iff_le (ρ : G →* G') (H : Subgroup G) [H.Normal]
    (h : H ≤ ρ.ker) :
    Function.Injective (theorem_6_4_6_lift ρ H h) ↔ ρ.ker ≤ H :=
  by
    rw [theorem_6_4_6_injective_iff ρ H h]
    exact ⟨fun heq ↦ heq.ge, fun hrev ↦ le_antisymm h hrev⟩

end Ch6

end
