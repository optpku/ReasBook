/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Tactic.Abel
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.FinsetSum

/-!
# Internal direct products of two additive subgroups

This module owns the reusable coordinate-sum map for two additive subgroups `H₁, H₂` of an
abelian group and its equivalence onto the subgroup sum `H₁ ⊔ H₂` when `H₁ ⊓ H₂ = ⊥`.
-/

public section

universe u

namespace AddSubgroup

variable {G : Type u} [AddCommGroup G]

/-- The coordinate-sum homomorphism `ρ : H₁ × H₂ →+ G`, `(a₁, a₂) ↦ a₁ + a₂`. -/
noncomputable def internalDirectProductMap (H₁ H₂ : AddSubgroup G) : H₁ × H₂ →+ G :=
  H₁.subtype.coprod H₂.subtype

/-- The coordinate-sum homomorphism sends a pair `(a₁, a₂)` to `a₁ + a₂`. -/
theorem internalDirectProductMap_apply (H₁ H₂ : AddSubgroup G) (a : H₁ × H₂) :
    internalDirectProductMap H₁ H₂ a = (a.1 : G) + (a.2 : G) :=
  by
    unfold internalDirectProductMap
    rfl

/-- The range of the coordinate-sum homomorphism is the subgroup sum `H₁ ⊔ H₂`. -/
theorem range_internalDirectProductMap (H₁ H₂ : AddSubgroup G) :
    (internalDirectProductMap H₁ H₂).range = H₁ ⊔ H₂ :=
  by
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp hx
      exact AddSubgroup.mem_sup.mpr ⟨a.1, a.1.2, a.2, a.2.2,
        (internalDirectProductMap_apply H₁ H₂ a).symm.trans ha⟩
    · intro hx
      obtain ⟨a, ha, b, hb, he⟩ := AddSubgroup.mem_sup.mp hx
      refine AddMonoidHom.mem_range.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      simpa only [internalDirectProductMap_apply] using he

/-- The coordinate-sum homomorphism with codomain restricted to the subgroup sum
`H₁ ⊔ H₂`. -/
noncomputable def internalDirectProductMapSum (H₁ H₂ : AddSubgroup G) :
    H₁ × H₂ →+ (H₁ ⊔ H₂ : AddSubgroup G) where
  toFun a := ⟨(a.1 : G) + (a.2 : G), AddSubgroup.mem_sup.mpr ⟨a.1, a.1.2, a.2, a.2.2, rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by
    simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add]
    abel)

/-- The cod-restricted coordinate-sum homomorphism is the source map `ρ`. -/
theorem internalDirectProductMapSum_apply (H₁ H₂ : AddSubgroup G) (a : H₁ × H₂) :
    (internalDirectProductMapSum H₁ H₂ a : G) = (a.1 : G) + (a.2 : G) :=
  by
    unfold internalDirectProductMapSum
    rfl

/-- The cod-restricted coordinate-sum homomorphism is the codomain restriction of
`internalDirectProductMap`. -/
theorem internalDirectProductMapSum_toAddMonoidHom (H₁ H₂ : AddSubgroup G) :
    internalDirectProductMapSum H₁ H₂ =
      (internalDirectProductMap H₁ H₂).codRestrict (H₁ ⊔ H₂) (fun a ↦ by
        rw [← range_internalDirectProductMap H₁ H₂]
        exact ⟨a, rfl⟩) :=
  by
    apply AddMonoidHom.ext
    intro a
    apply Subtype.ext
    exact (internalDirectProductMap_apply H₁ H₂ a).symm

/-- The source hypothesis `H₁ ∩ H₂ = {0_G}` of `Theorem 6.4.7`: the two additive subgroups of the
abelian group `G` are disjoint. -/
abbrev IsInternalDirectProduct (H₁ H₂ : AddSubgroup G) : Prop :=
  H₁ ⊓ H₂ = ⊥

/-- An explicit pair `(a₁, a₂)` with `a₁ ∈ H₁`, `a₂ ∈ H₂` and `a₁ + a₂ = x` for an element `x`
of the subgroup sum `H₁ ⊔ H₂`, extracted from `AddSubgroup.mem_sup`. -/
theorem mem_sup_decomposition (H₁ H₂ : AddSubgroup G) (x : (H₁ ⊔ H₂ : AddSubgroup G)) :
    ∃ p : H₁ × H₂, (p.1 : G) + (p.2 : G) = (x : G) :=
  by
    obtain ⟨a, ha, b, hb, eq⟩ := AddSubgroup.mem_sup.mp x.property
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), eq⟩

/-- The `H₁`-coordinate of an explicit decomposition `x = a₁ + b₂` of an element `x` of the
subgroup sum `H₁ ⊔ H₂`, with `a₁ ∈ H₁` and `b₂ ∈ H₂`. -/
noncomputable def internalDirectProductFstCoord (H₁ H₂ : AddSubgroup G)
    (x : (H₁ ⊔ H₂ : AddSubgroup G)) : H₁ :=
  (mem_sup_decomposition H₁ H₂ x).choose.1

/-- The `H₂`-coordinate of an explicit decomposition `x = a₁ + b₂` of an element `x` of the
subgroup sum `H₁ ⊔ H₂`, with `a₁ ∈ H₁` and `b₂ ∈ H₂`. -/
noncomputable def internalDirectProductSndCoord (H₁ H₂ : AddSubgroup G)
    (x : (H₁ ⊔ H₂ : AddSubgroup G)) : H₂ :=
  (mem_sup_decomposition H₁ H₂ x).choose.2

/-- For disjoint additive subgroups, any two decompositions `a₁ + a₂ = a₁' + a₂'` with
`a₁, a₁' ∈ H₁` and `a₂, a₂' ∈ H₂` have the same `H₁`-component. -/
theorem internalDirectProductCoord_unique (H₁ H₂ : AddSubgroup G)
    (h : IsInternalDirectProduct H₁ H₂) {a₁ a₁' : H₁} {a₂ a₂' : H₂}
    (heq : (a₁ : G) + (a₂ : G) = (a₁' : G) + (a₂' : G)) : a₁ = a₁' :=
  by
    have eq : (a₁ : G) - (a₁' : G) = (a₂' : G) - (a₂ : G) := by
      calc
        _ = ((a₁ : G) + a₂) - ((a₁' : G) + a₂') + ((a₂' : G) - a₂) := by abel
        _ = _ := by rw [heq, sub_self, zero_add]
    have hm : (a₁ : G) - (a₁' : G) ∈ H₁ ⊓ H₂ :=
      ⟨H₁.sub_mem a₁.property a₁'.property, eq.symm ▸ H₂.sub_mem a₂'.property a₂.property⟩
    have hz : (a₁ : G) - (a₁' : G) = 0 := by simpa [h] using hm
    exact Subtype.ext (sub_eq_zero.mp hz)

/-- The coordinate-sum homomorphism of two additive subgroups as the coordinate sum of the
ordered pair of subgroups `(H₁, H₂)`, as in the general coordinate sum of `Example 6.4.11`. -/
noncomputable def coordSumMap (H₁ H₂ : AddSubgroup G) : H₁ × H₂ →+ G :=
  internalDirectProductMap H₁ H₂

/-- The coordinate-sum map of two additive subgroups sends `(a₁, a₂)` to `a₁ + a₂`. -/
theorem coordSumMap_apply (H₁ H₂ : AddSubgroup G) (a : H₁ × H₂) :
    coordSumMap H₁ H₂ a = (a.1 : G) + (a.2 : G) :=
  internalDirectProductMap_apply H₁ H₂ a

/-- For disjoint additive subgroups, the coordinate-sum map into `G` is injective. -/
theorem coordSumMap_injective (H₁ H₂ : AddSubgroup G) (h : IsInternalDirectProduct H₁ H₂) :
    Function.Injective (coordSumMap H₁ H₂) :=
  by
    intro a b eq
    have he : (a.1 : G) + a.2 = (b.1 : G) + b.2 := by simpa only [coordSumMap_apply] using eq
    have hf := internalDirectProductCoord_unique H₁ H₂ h he
    apply Prod.ext hf
    apply Subtype.ext
    rw [hf] at he
    exact add_left_cancel he

/-- The range of the coordinate-sum map of two additive subgroups is the subgroup sum
`H₁ ⊔ H₂`. -/
theorem coordSumMap_range (H₁ H₂ : AddSubgroup G) :
    (coordSumMap H₁ H₂).range = H₁ ⊔ H₂ :=
  range_internalDirectProductMap H₁ H₂

/-- The canonical additive equivalence `H₁ ⊔ H₂ ≃+ ⊤` supplied by the spanning hypothesis
`H₁ ⊔ H₂ = ⊤`. -/
noncomputable def topAddEquivSup (H₁ H₂ : AddSubgroup G) (htop : H₁ ⊔ H₂ = ⊤) :
    (H₁ ⊔ H₂ : AddSubgroup G) ≃+ (⊤ : AddSubgroup G) :=
  { toFun := fun x ↦ ⟨x, htop ▸ x.2⟩
    invFun := fun x ↦ ⟨x, by rw [htop]; exact x.2⟩
    left_inv := fun x ↦ rfl
    right_inv := fun x ↦ rfl
    map_add' := fun x y ↦ rfl }

/-- The coordinate-sum map of two additive subgroups, with codomain restricted to the subgroup
sum `H₁ ⊔ H₂`. -/
noncomputable def coordSumMapSum (H₁ H₂ : AddSubgroup G) :
    H₁ × H₂ →+ (H₁ ⊔ H₂ : AddSubgroup G) :=
  (coordSumMap H₁ H₂).codRestrict (H₁ ⊔ H₂) (by
    intro x
    rw [← coordSumMap_range H₁ H₂]
    exact AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)

/-- The codomain-restricted coordinate-sum map sends `(a₁, a₂)` to `a₁ + a₂`. -/
theorem coordSumMapSum_apply_coe (H₁ H₂ : AddSubgroup G) (a : H₁ × H₂) :
    (coordSumMapSum H₁ H₂ a : G) = (a.1 : G) + (a.2 : G) :=
  coordSumMap_apply H₁ H₂ a

/-- For disjoint additive subgroups, the codomain-restricted coordinate-sum map
`H₁ × H₂ →+ H₁ ⊔ H₂` is bijective. -/
theorem coordSumMapSum_bijective (H₁ H₂ : AddSubgroup G) (h : IsInternalDirectProduct H₁ H₂) :
    Function.Bijective (coordSumMapSum H₁ H₂) :=
  by
    constructor
    · intro a b hEq
      exact coordSumMap_injective H₁ H₂ h (congrArg Subtype.val hEq)
    · intro x
      obtain ⟨a, ha⟩ := mem_sup_decomposition H₁ H₂ x
      exact ⟨a, Subtype.ext ((coordSumMapSum_apply_coe H₁ H₂ a).trans ha)⟩

end AddSubgroup

end
