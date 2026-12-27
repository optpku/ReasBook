/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic.Abel
public import NumberFields_Keune_2023.Ch15.Theorem_15_129_TraceElt

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] [Fintype G] [Fintype (Abelianization G)]
  {M : Type v} [AddCommGroup M] [Module (MonoidAlgebra ℤ (Abelianization G)) M]

set_option maxHeartbeats 2000000 in
/-- The regular augmentation-ideal component ensures that the annihilator
is invariant, including when the target module has torsion. -/
lemma trace_crossed (d : G → M)
    (hd : ∀ g h, d (g * h) = d g +
      MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) • d h) (g : G) :
    ∑ a : Abelianization G, MonoidAlgebra.of ℤ (Abelianization G) a • d g = 0 := by
  let t := (MonoidAlgebra.of ℤ (Abelianization G)).comp (Abelianization.of : G →* _)
  let D : G → MonoidAlgebra ℤ (Abelianization G) × M := fun x => (t x - 1,d x)
  have hD (x y : G) : D (x*y) = D x + t x • D y := by
    apply Prod.ext
    · change t (x*y) - 1 = t x - 1 + t x * (t y - 1)
      rw [map_mul,mul_sub,mul_one]
      abel
    · exact hd x y
  obtain ⟨r,hr,hp,hl⟩ := determinant (aug (Abelianization G)) D t (fun _ => aug_of _) hD
  have hi (a : Abelianization G) :
      r * (MonoidAlgebra.of ℤ (Abelianization G) a - 1) = 0 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) a
    exact congrArg Prod.fst (hr x)
  have hz : r • d g = 0 := congrArg Prod.snd (hr g)
  rw [← Finset.sum_smul]
  change traceElt (Abelianization G) • d g = 0
  rcases invariant r hi hp hl with he | he
  · exact he ▸ hz
  · rwa [he,neg_smul,neg_eq_zero] at hz

end Subgroup.NFTransfer
