/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Card

/-!
# The `S`-coordinate cube of a basis and its hyperplane slices (Exercise 13.5.4)

Shoup, Exercise 13.22 (Chapter 13, §13.5): for a vector space `V` over a field `F` with basis
`{α_i}_{i = 1}^n`, a finite non-empty `S ⊆ F` and the set of `S`-coordinate combinations
`B = {∑_{i = 1}^n c_i α_i : c_1, …, c_n ∈ S}`, one has `|B ∩ W| ≤ |S|^(n - 1)` for every proper
subspace `W ⊊ V`.

This module owns the reusable primitive for that count: the data definition `Module.Basis.coordinateCube`
sending a basis `b` and a finite `S` to the source's set `B` as a `Set V`, together with its
specification lemmas (`coordinateCube_def`, `mem_coordinateCube`), its finiteness/cardinality
companion, the slicing lemma identifying `B ∩ ker φ` with the `S`-tuples satisfying the coordinate
equation `∑ i, c i * φ (b i) = 0` for a functional `φ`, and the hyperplane slice bound
`coordinateCube_inter_ker_le`. The source-facing bound for a proper subspace is stated in the
sibling target `Ch13.Exercise_13_5_4`, which imports this module; other counting items in §13.5/§13.6
may import it directly.

The coordinate picture is `B = repr.symm '' {c : ι →₀ F | ∀ i, c i ∈ S}`, i.e. the image of the
`S`-valued coordinate functions under the reconstruction map `repr.symm = ∑ i, c i • b i`. Here `ι`
is the index type of the basis, so `Fintype.card ι` plays the role of the source's `n`.
-/

public section

universe u v w

namespace Module.Basis

variable {ι : Type u} {F : Type v} {V : Type w}
variable [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The `S`-coordinate cube of the basis `b`, i.e. the source's set `B` of all `S`-coordinate
combinations `B = {∑ i, c i • b i : ∀ i, c i ∈ S}`. It is the image of the `S`-valued coordinate
functions under the reconstruction map `b.repr.symm`. This is the data owner of `B`; its
non-computational content uses only `propext`, `Classical.choice` and `Quot.sound`. -/
noncomputable def coordinateCube (b : Module.Basis ι F V) (S : Finset F) : Set V :=
  ⇑b.repr.symm '' {c : ι →₀ F | ∀ i, c i ∈ S}

/-- Definitional specification of `Module.Basis.coordinateCube`: the cube is the image of the
`S`-valued coordinate functions `{c : ι →₀ F | ∀ i, c i ∈ S}` under `b.repr.symm`. -/
theorem coordinateCube_def (b : Module.Basis ι F V) (S : Finset F) :
    coordinateCube b S = ⇑b.repr.symm '' {c : ι →₀ F | ∀ i, c i ∈ S} := by
  simp [coordinateCube]

/-- Membership in the `S`-coordinate cube: `v ∈ coordinateCube b S` iff `v` has a coordinate
representation `c : ι →₀ F` all of whose coefficients lie in `S` and whose reconstruction is `v`,
i.e. `b.repr.symm c = v`. -/
theorem mem_coordinateCube (b : Module.Basis ι F V) (S : Finset F) (v : V) :
    v ∈ coordinateCube b S ↔ ∃ c : ι →₀ F, (∀ i, c i ∈ S) ∧ b.repr.symm c = v := by
  simp [coordinateCube]

/-- Membership in the `S`-coordinate cube in the source's summation form: `v ∈ coordinateCube b S`
iff `v = ∑ i, c i • b i` for some coordinate function `c` with all `c i ∈ S`. This is the literal
reading of the source's `B = {∑ i, c i • α i : c i ∈ S}`. -/
theorem mem_coordinateCube_iff_sum [Fintype ι] (b : Module.Basis ι F V) (S : Finset F) (v : V) :
    v ∈ coordinateCube b S ↔ ∃ c : ι →₀ F, (∀ i, c i ∈ S) ∧ ∑ i, c i • b i = v := by
  rw [mem_coordinateCube]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun i ↦ by simp]⟩
  · rintro ⟨c, hc, hcv⟩
    exact ⟨c, hc, by rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun i ↦ by simp, hcv]⟩

/-- The `S`-coordinate cube is finite: it is the image, under the reconstruction map, of the finite
set of `S`-valued coordinate functions supported in `S` (each coefficient `c i` lies in the finite
set `S`, and away from `S` all coefficients vanish because `0 ∈ S` whenever `S` is non-empty). -/
theorem coordinateCube_finite (b : Module.Basis ι F V) (S : Finset F) :
    (coordinateCube b S).Finite :=
  sorry

/-- Cardinality bound for the `S`-coordinate cube: over a finite basis index type the cube has at
most `|S| ^ n` elements, where `n = Fintype.card ι`. This is the special case of the source bound
that takes the whole space instead of a proper subspace. -/
theorem coordinateCube_ncard_le (b : Module.Basis ι F V) (S : Finset F) [Fintype ι] :
    (coordinateCube b S).ncard ≤ S.card ^ Fintype.card ι :=
  sorry

/-- Slicing the `S`-coordinate cube by a functional: `v ∈ coordinateCube b S ∩ ker φ` iff `v` has an
`S`-valued coordinate representation `c` whose coefficients satisfy the linear coordinate equation
`∑ i, c i * φ (b i) = 0`. This identifies `B ∩ ker φ` with the `S`-tuples lying on the coordinate
hyperplane `∑ i, c i * φ (b i) = 0`, the structure used to count `B ∩ W`. -/
theorem mem_coordinateCube_ker_iff [Fintype ι] (b : Module.Basis ι F V) (S : Finset F)
    (φ : Module.Dual F V) (v : V) :
    v ∈ coordinateCube b S ∩ {v : V | φ v = 0} ↔
      ∃ c : ι →₀ F, (∀ i, c i ∈ S) ∧ (∑ i, c i * φ (b i)) = 0 ∧ ∑ i, c i • b i = v :=
  sorry

/-- Hyperplane slice bound, the core of Exercise 13.22: for a nonzero functional `φ` and a finite
non-empty `S`, the slice `B ∩ ker φ` of the `S`-coordinate cube has at most `|S| ^ (n - 1)`
elements, where `n = Fintype.card ι`. A nonzero `φ` is needed so that the coordinate hyperplane is a
proper one and the pinning argument applies. -/
theorem coordinateCube_inter_ker_le (b : Module.Basis ι F V) (S : Finset F) (hS : S.Nonempty)
    [Fintype ι] (φ : Module.Dual F V) (hφ : φ ≠ 0) :
    (coordinateCube b S ∩ {v : V | φ v = 0}).ncard ≤ S.card ^ (Fintype.card ι - 1) :=
  sorry

/-- A nonzero functional is nonzero on some basis vector: if `φ ≠ 0` then `φ (b i) ≠ 0` for some
`i`. This is the well-definedness step making the coordinate hyperplane `∑ i, c i * φ (b i) = 0` a
genuine proper hyperplane in the coordinates of the basis `b`. -/
theorem exists_coordinate_ne_zero (b : Module.Basis ι F V) (φ : Module.Dual F V) (hφ : φ ≠ 0) :
    ∃ i : ι, φ (b i) ≠ 0 :=
  sorry

/-- The kernel of a nonzero functional is a proper subspace: `φ ≠ 0` implies `ker φ < ⊤`. -/
theorem ker_lt_top_of_ne_zero (φ : Module.Dual F V) (hφ : φ ≠ 0) : φ.ker < ⊤ :=
  sorry

/-- Existence of a nonzero functional annihilating a proper subspace: for `W ≠ ⊤` there is a
nonzero `φ : Dual F V` with `W ≤ ker φ`. This supplies the hyperplane containing `W` used to
descend the slice bound of `coordinateCube_inter_ker_le` to the source's `B ∩ W`. -/
theorem exists_ne_zero_le_ker (W : Submodule F V) (hW : W ≠ ⊤) :
    ∃ φ : Module.Dual F V, φ ≠ 0 ∧ W ≤ φ.ker :=
  Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hW)

end Module.Basis

end
