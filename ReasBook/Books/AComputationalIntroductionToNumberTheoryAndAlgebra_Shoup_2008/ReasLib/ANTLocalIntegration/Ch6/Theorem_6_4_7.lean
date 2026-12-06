/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_4_7_InternalProduct
public import Mathlib.GroupTheory.Complement

/-!
# Theorem 6.4.7: the internal direct product of two subgroups

Shoup, Theorem 6.25 (carried under this item's label `Theorem 6.4.7`): for an abelian group `G`
with additive subgroups `H₁, H₂` satisfying `H₁ ∩ H₂ = {0_G}`, the coordinate-sum map
`ρ : H₁ × H₂ → H₁ + H₂`, `(a₁, a₂) ↦ a₁ + a₂`, is a group isomorphism.

The main owner is the bundled additive equivalence `prodAddEquivSup : H₁ × H₂ ≃+ H₁ ⊔ H₂`
(`H₁ ⊔ H₂` is the source subgroup sum), together with companions for its value formula, its
inverse decomposition, bijectivity, additivity, and source-faithful bridges to the ambient-group
notion `AddSubgroup.IsComplement'` (which also requires `H₁ ⊔ H₂ = ⊤`). The reusable
coordinate-sum map and equivalence live in the imported
`Ch6.Theorem_6_4_7_InternalProduct` foundation.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- Theorem 6.4.7 (Shoup, Theorem 6.25): for an abelian group `G` and additive subgroups
`H₁, H₂` of `G` with `H₁ ⊓ H₂ = ⊥` (the source condition `H₁ ∩ H₂ = {0_G}`), the
coordinate-sum map `ρ : H₁ × H₂ → H₁ + H₂`, `(a₁, a₂) ↦ a₁ + a₂`, is a group isomorphism, i.e.
an additive equivalence `H₁ × H₂ ≃+ (H₁ ⊔ H₂)`; the source's subgroup sum `H₁ + H₂` is the
lattice supremum `H₁ ⊔ H₂`. -/
noncomputable def prodAddEquivSup (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥) :
    H₁ × H₂ ≃+ (H₁ ⊔ H₂ : AddSubgroup G) :=
  AddEquiv.ofBijective (AddSubgroup.coordSumMapSum H₁ H₂)
    (AddSubgroup.coordSumMapSum_bijective H₁ H₂ h)

/-- The forward map of `prodAddEquivSup` sends `(a₁, a₂)` to `a₁ + a₂`. -/
theorem prodAddEquivSup_apply_coe (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥)
    (a : H₁ × H₂) :
    (((prodAddEquivSup H₁ H₂ h a : (H₁ ⊔ H₂ : AddSubgroup G))) : G) =
      (a.1 : G) + (a.2 : G) :=
  AddSubgroup.coordSumMapSum_apply_coe H₁ H₂ a

/-- The inverse of `prodAddEquivSup` sends `x` to a coordinate decomposition `(a₁, a₂)` with
`a₁ + a₂ = x`. -/
theorem prodAddEquivSup_symm_apply (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥)
    (x : (H₁ ⊔ H₂ : AddSubgroup G)) :
    (((prodAddEquivSup H₁ H₂ h).symm x).1 : G) +
        (((prodAddEquivSup H₁ H₂ h).symm x).2 : G) = (x : G) :=
  by
    let e := prodAddEquivSup H₁ H₂ h
    rw [← prodAddEquivSup_apply_coe H₁ H₂ h (e.symm x)]
    exact congrArg Subtype.val (e.apply_symm_apply x)

/-- The coordinate-sum map of `Theorem 6.4.7` is bijective onto `H₁ ⊔ H₂`. -/
theorem prodAddEquivSup_bijective (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥) :
    Function.Bijective (prodAddEquivSup H₁ H₂ h) :=
  (prodAddEquivSup H₁ H₂ h).bijective

/-- The source isomorphism `ρ` of `Theorem 6.4.7` is a group homomorphism: it sends a sum of
coordinate pairs to the sum of the images. -/
theorem prodAddEquivSup_map_add (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥) (a b : H₁ × H₂) :
    (prodAddEquivSup H₁ H₂ h (a + b) : (H₁ ⊔ H₂ : AddSubgroup G)) =
      prodAddEquivSup H₁ H₂ h a + prodAddEquivSup H₁ H₂ h b :=
  (prodAddEquivSup H₁ H₂ h).map_add a b

/-! ### Bridges to the ambient-group complement notion

The bundled equivalence `prodAddEquivSup` has codomain the subgroup sum `H₁ ⊔ H₂`, whereas the
mathlib notion `AddSubgroup.IsComplement' H₁ H₂` asks that the coordinate-sum map
`(+) : H₁ × H₂ → G` into the ambient group be bijective. The following companions state that
relation honestly: unconditionally the map into `G` is injective with range `H₁ ⊔ H₂`, and only
under the spanning condition `H₁ ⊔ H₂ = ⊤` does it become `IsComplement'`. -/

/-- Without any spanning condition, the coordinate-sum map `ρ : H₁ × H₂ → G` into the ambient
abelian group is injective when `H₁ ⊓ H₂ = ⊥`. -/
theorem prodAddEquivSup_injective (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥) :
    Function.Injective (AddSubgroup.internalDirectProductMap H₁ H₂) :=
  by
    intro a b eq
    apply AddSubgroup.coordSumMap_injective H₁ H₂ h
    simpa only [AddSubgroup.coordSumMap_apply, AddSubgroup.internalDirectProductMap_apply] using eq

/-- The range of the coordinate-sum map `ρ : H₁ × H₂ → G` of `Theorem 6.4.7` is the subgroup sum
`H₁ + H₂`, i.e. `H₁ ⊔ H₂`. -/
theorem prodAddEquivSup_range (H₁ H₂ : AddSubgroup G) :
    (AddSubgroup.internalDirectProductMap H₁ H₂).range = H₁ ⊔ H₂ :=
  AddSubgroup.range_internalDirectProductMap H₁ H₂

/-- When the two subgroups span the ambient group, so that the source's subgroup sum equals `G`,
the disjointness hypothesis of `Theorem 6.4.7` makes the coordinate-sum map
`(+) : H₁ × H₂ → G` into the ambient group bijective, i.e. `H₁` and `H₂` are complements in the
mathlib sense `AddSubgroup.IsComplement'`. -/
theorem prodAddEquivSup_isComplement' (H₁ H₂ : AddSubgroup G) (h : H₁ ⊓ H₂ = ⊥)
    (htop : H₁ ⊔ H₂ = ⊤) : AddSubgroup.IsComplement' H₁ H₂ :=
  by
    apply (AddSubgroup.isComplement_iff_bijective H₁ H₂).mpr
    have hf : (fun x : H₁ × H₂ ↦ (x.1 : G) + x.2) = AddSubgroup.internalDirectProductMap H₁ H₂ := by
      funext x
      exact (AddSubgroup.internalDirectProductMap_apply H₁ H₂ x).symm
    rw [hf]
    refine ⟨prodAddEquivSup_injective H₁ H₂ h, ?_⟩
    intro g
    have hg : g ∈ (AddSubgroup.internalDirectProductMap H₁ H₂).range := by
      rw [prodAddEquivSup_range, htop]
      exact AddSubgroup.mem_top g
    exact AddMonoidHom.mem_range.mp hg

/-- `H₁` and `H₂` are complements in the ambient group if and only if the coordinate-sum map
`ρ : H₁ × H₂ → G` of `Theorem 6.4.7` is bijective and the source's subgroup sum `H₁ + H₂` equals
the whole ambient group `G`. -/
theorem prodAddEquivSup_isComplement'_iff (H₁ H₂ : AddSubgroup G) :
    AddSubgroup.IsComplement' H₁ H₂ ↔
      Function.Bijective (AddSubgroup.internalDirectProductMap H₁ H₂) ∧ H₁ ⊔ H₂ = ⊤ :=
  by
    have hf : (fun x : H₁ × H₂ ↦ (x.1 : G) + x.2) = AddSubgroup.internalDirectProductMap H₁ H₂ := by
      funext x
      exact (AddSubgroup.internalDirectProductMap_apply H₁ H₂ x).symm
    have hh : AddSubgroup.IsComplement' H₁ H₂ ↔ Function.Bijective (AddSubgroup.internalDirectProductMap H₁ H₂) := by
      rw [← hf]
      exact AddSubgroup.isComplement_iff_bijective H₁ H₂
    constructor
    · intro h
      have hm := hh.mp h
      refine ⟨hm, top_unique ?_⟩
      intro g _
      rw [← prodAddEquivSup_range]
      exact AddMonoidHom.mem_range.mpr (hm.2 g)
    · exact fun h ↦ hh.mpr h.1

end Ch6

end
