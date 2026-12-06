/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The finitely supported functions as a subgroup

For a set `I` and an abelian group `G`, write `Map(I, G)` for the group of all functions `I → G`
under pointwise addition, and `Map#(I, G)` for the subset of functions that are nonzero at at most
finitely many indices, i.e. those `f : I → G` with `(Function.support f).Finite`.

The functions with finite support are exactly the finitely supported functions `I →₀ G`, and the
underlying-function map `⇑· : (I →₀ G) →+ (I → G)` is the canonical additive homomorphism
`Finsupp.coeFnAddHom`. Its range is therefore the bundled additive subgroup of `Map(I, G)` whose
carrier is `Map#(I, G)`, which is the subgroup structure carried by the finitely supported
functions.
-/

@[expose] public section

universe u v

namespace Ch6.Exercise_6_2_7

/-- The subgroup `Map#(I, G)` of `Map(I, G)` consists of the functions that are nonzero at at most
finitely many indices, realized as the range of the canonical embedding of the finitely supported
functions `Finsupp.coeFnAddHom : (I →₀ G) →+ (I → G)`. -/
noncomputable def mapSharpSubgroup (I : Type u) (G : Type v) [AddCommGroup G] :
    AddSubgroup (I → G) :=
  (Finsupp.coeFnAddHom : (I →₀ G) →+ (I → G)).range

/-- A function `f : I → G` lies in `Map#(I, G)` — the subgroup `mapSharpSubgroup I G` of
`Map(I, G)` — if and only if `f` is nonzero at at most finitely many indices, that is
`(Function.support f).Finite`. -/
theorem mapSharpSubgroup_mem_iff {I : Type u} {G : Type v} [AddCommGroup G] (f : I → G) :
    f ∈ mapSharpSubgroup I G ↔ (Function.support f).Finite := by
  rw [mapSharpSubgroup, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    change Function.HasFiniteSupport ⇑g
    exact Finsupp.hasFiniteSupport g
  · intro hf
    exact ⟨Finsupp.ofSupportFinite f hf, Finsupp.ofSupportFinite_coe (hf := hf)⟩

/-- The carrier of `Map#(I, G)`, viewed as a set of functions `I → G`, is exactly the set of
functions that are nonzero at at most finitely many indices:
`(mapSharpSubgroup I G : Set (I → G)) = {f : I → G | (Function.support f).Finite}`. -/
theorem mapSharpSubgroup_coe_eq {I : Type u} {G : Type v} [AddCommGroup G] :
    (mapSharpSubgroup I G : Set (I → G)) = {f : I → G | (Function.support f).Finite} := by
  ext f
  exact mapSharpSubgroup_mem_iff f

/-- A function `f : I → G` lies in `Map#(I, G)` if and only if it is the underlying function of a
finitely supported function `g : I →₀ G`. -/
theorem mapSharpSubgroup_mem_iff_exists {I : Type u} {G : Type v} [AddCommGroup G] (f : I → G) :
    f ∈ mapSharpSubgroup I G ↔ ∃ g : I →₀ G, (g : I → G) = f := by
  rw [mapSharpSubgroup, AddMonoidHom.mem_range]
  exact Iff.rfl

/-- The subgroup `Map#(I, G)` contains every underlying function of a finitely supported function
`g : I →₀ G`. -/
theorem mapSharpSubgroup_coe_mem {I : Type u} {G : Type v} [AddCommGroup G] (g : I →₀ G) :
    (g : I → G) ∈ mapSharpSubgroup I G :=
  (mapSharpSubgroup_mem_iff_exists (g : I → G)).mpr ⟨g, rfl⟩

/-- `Map#(I, G)` is a subgroup of the additive group `Map(I, G)`: the set of functions `f : I → G`
that are nonzero at at most finitely many indices is closed under the group operations, being the
carrier of the subgroup `mapSharpSubgroup I G`. -/
theorem mapSharpSubgroup_add {I : Type u} {G : Type v} [AddCommGroup G]
    {f g : I → G} (hf : f ∈ mapSharpSubgroup I G) (hg : g ∈ mapSharpSubgroup I G) :
    f + g ∈ mapSharpSubgroup I G :=
  (mapSharpSubgroup (I := I) (G := G)).add_mem hf hg

end Ch6.Exercise_6_2_7

end
