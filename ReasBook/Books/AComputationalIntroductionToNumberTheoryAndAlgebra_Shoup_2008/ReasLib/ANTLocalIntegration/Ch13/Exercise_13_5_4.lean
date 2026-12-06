/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Exercise_13_5_4_Lattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exercise 13.5.4: bounding `|B ∩ W|` by `|S| ^ (n - 1)`

Shoup, Exercise 13.22 (Chapter 13, §13.5): let `V` be a vector space over a field `F` with basis
`{α_i}_{i = 1}^n`, let `S` be a finite non-empty subset of `F`, and let
`B = {∑_{i = 1}^n c_i α_i : c_1, …, c_n ∈ S}` be the set of `S`-coordinate combinations. Then every
proper subspace `W ⊊ V` satisfies `|B ∩ W| ≤ |S| ^ (n - 1)`.

The source object `B` is owned by `Module.Basis.coordinateCube` in
`Ch13.Exercise_13_5_4_Lattice`, where the coefficient-cube count and its hyperplane slice bound
`Module.Basis.coordinateCube_inter_ker_le` live. This file holds the labeled source-facing bound,
obtained by choosing a nonzero functional `φ` with `W ≤ ker φ` (see
`Module.Basis.exists_ne_zero_le_ker`) and applying the slice bound inside `ker φ`.
-/

public section

universe u v w

variable {ι : Type u} {F : Type v} {V : Type w}
variable [DivisionRing F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Exercise 13.5.4 (Shoup, Exercise 13.22): let `V` be a finite-dimensional vector space over `F`
with basis `b`, let `S` be a finite non-empty subset of `F`, and let
`B = coordinateCube b S = {∑ i, c i • b i : ∀ i, c i ∈ S}` be the set of `S`-coordinate
combinations. Then every proper subspace `W ⊊ V` satisfies `|B ∩ W| ≤ |S| ^ (n - 1)`, where
`n = Fintype.card ι` is the size of the basis. -/
theorem exercise_13_5_4 [Fintype ι] (b : Module.Basis ι F V) (S : Finset F) (hS : S.Nonempty)
    (W : Submodule F V) (hW : W ≠ ⊤) :
    (Module.Basis.coordinateCube b S ∩ (W : Set V)).ncard ≤ S.card ^ (Fintype.card ι - 1) :=
  sorry

end

/-!
Canonical owners consumed by this item:

* `Module.Basis.repr`, `Module.Basis.repr_symm_apply` — coordinates of a basis and the
  reconstruction `∑ i, c i • b i`.
* `Module.finrank`, `Submodule.finrank_lt`, `Submodule.eq_top_iff_finrank_eq` — the dimension gap
  `dim W < n` underpinning `W ≠ ⊤`.
* `Submodule.exists_le_ker_of_lt_top`, `Submodule.mem_dualAnnihilator` — the nonzero functional
  vanishing on `W`.
* `Set.ncard_image_le`, `Set.Finite.image`, `Fintype.card_le_of_surjective`, `Fintype.card_fun` —
  the fiber-counting engines for the bound.
-/

#check @Module.Basis.coordinateCube
#check @Module.Basis.mem_coordinateCube
#check @Module.Basis.coordinateCube_inter_ker_le
#check @Submodule.finrank_lt
#check @Submodule.eq_top_iff_finrank_eq
#check @Submodule.exists_le_ker_of_lt_top
#check @Set.ncard_image_le
#check @Fintype.card_le_of_surjective
#check @Module.Basis.repr_symm_apply
