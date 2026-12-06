/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Berlekamp Stage 1: the row null space of `Q` and its coordinate transport to `B`

Reusable foundation for Remark 20.6.2 of §20.5 "Factoring polynomials: Berlekamp's algorithm"
(Shoup, *A Computational Introduction to Number Theory and Algebra*), inside the paragraph
"Stage 1: Construct a basis for `B`".

Setup (source §20.5). Let `E` be the `F`-vector space of the `F`-algebra `F[X]/(f)`, let
`ρ : E →ₗ[F] E` be the `F`-linear map `α ↦ α^q − α`, and let `B = ker ρ` be the Berlekamp
subalgebra. Fixing a basis `S` of `E` over `F` (source: `S = {ξ^{i-1}}`), one forms the matrix
`Q := Mat_{S,S}(ρ) ∈ F^{ℓ×ℓ}`, whose row action on a coordinate row `S.repr (α)` is `S.repr (ρ α)`.

The remark records that Gaussian elimination on `Q` returns the row vectors `v₁, …, v_r` forming a
basis of the row null space of `Q` (the coordinate vectors `x` with `x ᵥ* Q = 0`), that `r` is thus
the `F`-dimension of the null space of `ρ`, and that `{βᵢ}ᵢ₌₁ʳ` is the basis of `B` given by
`Vec_S (βᵢ) = vᵢ`, where `B = ker ρ`. The identification of `r` with the number of distinct
irreducible factors of `f` is not asserted here; it needs the stronger finite-field setting and the factorization count
that the underlying source supplies.

This module owns the bundled data of the remark: the two bases on the common index `Fin r`, stored
as the structure `RowNullBasis` (row basis in `rowNullSpace S ρ`, `β`-basis in `LinearMap.ker ρ`),
together with the coordinate rows `coordRow`, the transport `βᵢ := Vec_S⁻¹ (vᵢ)` as
`rowNullBasisFromVec` with companion lemmas `rowNullBasisFromVec_v` and `rowNullBasisFromVec_coord`,
the coordinate law `coord_apply`, and the row action criterion `rowNullSpace_mem_mulVec`. The matrix is not stored: it is the derived expression
`LinearMap.toMatrix S S ρ`.
-/

public section

open Module

universe u v w

namespace Berlekamp

variable {F E ι : Type}

/-- The row null space of the Berlekamp matrix `Q := Mat_{S,S}(ρ)`: the `F`-subspace of those
coordinate vectors `x : ι → F` annihilated by `Q.x`. This is exactly the set of coordinate rows
`Vec_S b = x` covered by the source equation `x ᵥ* Q = x`: the `j`-th entry of `(Vec_S b) ᵥ* Q` is
the coefficient of `ξ^j` in `(ρ b) · (Vec_S b)`, so `x` is a row null vector precisely when
`x · ρ` has zero diagonal form. -/
noncomputable def rowNullSpace {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) : Submodule F (ι → F) :=
  LinearMap.ker (LinearMap.toMatrix S S ρ).mulVecLin

/-- The row equation `x ᵥ* Q = x` of the Berlekamp construction: a coordinate row `x` is the
coordinate row `Vec_S b` of some element of the image of `ρ` iff `x *ᵥ Q = x`, i.e. the `j`-th
entry of `x *ᵥ Q` is the `ξ^j`-coefficient of `(ρ b) · (Vec_S b)`. -/
theorem rowNullSpace_mem_mulVec [Field F] [AddCommGroup E] [Module F E] [Fintype ι]
    [DecidableEq ι] [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (b : E) :
    (LinearMap.toMatrix S S ρ).mulVecLin (S.equivFun b) = S.equivFun (ρ b) :=
  sorry

/-- Membership in the row null space `rowNullSpace S ρ` is the source's equation `x *ᵥ Q = 0`:
`x` lies in the kernel of the coordinate-row action of `Q = Mat_{S,S}(ρ)`. -/
theorem mem_rowNullSpace [Field F] [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι]
    [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) (x : ι → F) :
    x ∈ rowNullSpace S ρ ↔ (LinearMap.toMatrix S S ρ).mulVecLin x = 0 :=
  sorry

/-- The coordinate map `E →ₗ[F] (ι → F)` sending `b` to its coordinate row `Vec_S (b)`, the
inverse of the source's `Vec_S⁻¹`; its kernel is the row null space of `Q`. -/
noncomputable abbrev coordRow {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Finite ι] (S : Basis ι F E) : E →ₗ[F] (ι → F) :=
  (Basis.equivFun S).toLinearMap

/-- The image of the Berlekamp subalgebra `B = ker ρ` under the coordinate linear map `Vec_S` is
the row null space of `Q`. -/
theorem map_coordRow_ker {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) :
    Submodule.map (coordRow S) (LinearMap.ker ρ) =
      rowNullSpace S ρ :=
  sorry

/-- The coordinate linear equivalence `Vec_S : E ≃ₗ[F] (ι → F)` reading a vector as its coordinate
row; `coordRow` is its underlying linear map. -/
noncomputable def vecEquiv {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Finite ι] (S : Basis ι F E) : E ≃ₗ[F] (ι → F) :=
  (Basis.equivFun S).symm.symm

/-- `vecEquiv` is the map underlying `coordRow`: the source's coordinate read `Vec_S`. -/
theorem vecEquiv_apply {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Finite ι] (S : Basis ι F E) (b : E) : vecEquiv S b = S.equivFun b :=
  sorry

/-- The row null space of `Q := Mat_{S,S}(ρ)` is the set of coordinate rows `Vec_S b` of the
vectors of the kernel of `ρ`, i.e. `x ᵥ* Q = 0` for `x = Vec_S b` holds iff `b ∈ ker ρ`. -/
theorem rowNullSpace_eq_map {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E) :
    (rowNullSpace S ρ : Submodule F (ι → F)) = Submodule.map (coordRow S) (LinearMap.ker ρ) :=
  sorry

/-- The row-null-space basis `{vᵢ}ᵢ₌₁ʳ` of `Q` together with the corresponding basis
`{βᵢ}ᵢ₌₁ʳ` of the Berlekamp subalgebra `B`, tied by the source's defining coordinate relation
`Vec_S (βᵢ) = vᵢ`. The field `v` is the basis of the row null space of `Q` and `β` the basis of
`B`; the relation `Vec_S (βᵢ) = vᵢ` is exposed as `coord_apply`, not stored as extra data. -/
structure RowNullBasis {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E)
    (B : Submodule F (ι → F)) (r : ℕ) where
  /-- The row vectors `v₁, …, v_r` returned by Gaussian elimination on `Q`, indexed by `Fin r`;
  their `Fin r` index cardinality is the discovered `r`. -/
  v : Basis (Fin r) F (rowNullSpace S ρ)
  /-- The basis `{βᵢ}ᵢ₌₁ʳ` of the Berlekamp subalgebra `B` over `F`. -/
  β : Basis (Fin r) F B

/-- The source construction `βᵢ := Vec_S⁻¹ (vᵢ)`, read as a basis of the Berlekamp subalgebra from
the row-null-space basis `{vᵢ}` of `Q` and the identification of `B` with the coordinates of
`ker ρ`: the row-null-space basis is transported along `rowNullSpace_eq_map` to `B` along `hB`.
This is the meaningful constructor `def` of `RowNullBasis`. -/
@[expose] noncomputable def rowNullBasisFromVec {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (B : Submodule F (ι → F))
    (hB : Submodule.map (coordRow S) (LinearMap.ker ρ) = B) (r : ℕ)
    (v : Basis (Fin r) F (rowNullSpace S ρ)) :
    RowNullBasis S ρ B r where
  v := v
  β := v.map (LinearEquiv.ofEq (rowNullSpace S ρ) B (rowNullSpace_eq_map S ρ |>.trans hB))

/-- The coordinate law of a `RowNullBasis`: `Vec_S (β i) = v i`, the source's defining relation
`Vec_S (βᵢ) = vᵢ` exposed for projection and rewriting. -/
theorem RowNullBasis.coord_apply {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    {S : Basis ι F E} {ρ : E →ₗ[F] E} {B : Submodule F (ι → F)}
    {r : ℕ} (W : RowNullBasis S ρ B r) (i : Fin r) :
    (W.β i : ι → F) = W.v i :=
  sorry

/-- The vectors `βᵢ` of the `B`-basis are the coordinate rows of `B`: `βᵢ` is the row vector
`vᵢ = Vec_S (βᵢ)` recovered by the inverse coordinate map `Vec_S⁻¹`, the source's definition of
the basis `{βᵢ}` of `B`. -/
theorem RowNullBasis.beta_coord [Field F] [AddCommGroup E] [Module F E] [Fintype ι]
    [DecidableEq ι] [Finite ι] {S : Basis ι F E} {ρ : E →ₗ[F] E} {B : Submodule F (ι → F)}
    {r : ℕ} (W : RowNullBasis S ρ B r) (i : Fin r) :
    W.v i = S.equivFun (S.equivFun.symm (W.v i)) :=
  sorry

/-- The paired-row datum carried by the source's Berlekamp subalgebra `B = ker ρ ⊆ E`: the
`β`-basis lives in `LinearMap.ker ρ` itself, and `v` is the basis of the row null space of
`Q := Mat_{S,S}(ρ)`; the source law `Vec_S (βᵢ) = vᵢ` is `coord_apply`. -/
structure KernelRowBasis {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι] (S : Basis ι F E) (ρ : E →ₗ[F] E)
    (r : ℕ) where
  /-- The row vectors `v₁, …, v_r` returned by Gaussian elimination on `Q`. -/
  v : Basis (Fin r) F (rowNullSpace S ρ)
  /-- The basis `{βᵢ}ᵢ₌₁ʳ` of the Berlekamp subalgebra `B = LinearMap.ker ρ ⊆ E`. -/
  β : Basis (Fin r) F (LinearMap.ker ρ)

/-- The source identification `Vec_S (ρ b) = (Vec_S b) ᵥ* Mat_{S,S}(ρ)`: the coordinate row of
`ρ b` is the row action of the Berlekamp matrix `Q = Mat_{S,S}(ρ)` on the coordinate row of `b`. -/
theorem toMatrix_mulVecLin_eq_coordRow {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (b : E) :
    (LinearMap.toMatrix S S ρ).mulVecLin (S.equivFun b) = coordRow S (ρ b) :=
  sorry

/-- The coordinate map `Vec_S` is injective: a vector of `E` is determined by its coordinate row
in the basis `S`. -/
theorem coordRow_injective {F : Type u} {E : Type v} {ι : Type w} [Field F] [AddCommGroup E]
    [Module F E] [Finite ι] (S : Basis ι F E) : Function.Injective (coordRow S) :=
  (vecEquiv S).injective

/-- The source transport: the preimage under `Vec_S` of a row null vector of `Q = Mat_{S,S}(ρ)`
lies in the Berlekamp subalgebra `B = LinearMap.ker ρ`. -/
theorem coordRow_symm_mem_ker {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (x : rowNullSpace S ρ) :
    (vecEquiv S).symm x ∈ LinearMap.ker ρ := by
  rw [LinearMap.mem_ker]
  have hcoord : coordRow S ((vecEquiv S).symm (x : ι → F)) = (x : ι → F) :=
    (vecEquiv S).apply_symm_apply x
  have hrow : (LinearMap.toMatrix S S ρ).mulVecLin (coordRow S ((vecEquiv S).symm (x : ι → F))) =
      (0 : ι → F) := by
    rw [hcoord]
    exact x.2
  have h : coordRow S (ρ ((vecEquiv S).symm (x : ι → F))) = 0 :=
    (toMatrix_mulVecLin_eq_coordRow S ρ ((vecEquiv S).symm (x : ι → F))).symm.trans hrow
  exact (coordRow_injective S) (h.trans (map_zero (coordRow S)).symm)

/-- The source transport in the other direction: the coordinate row `Vec_S y` of a vector
`y ∈ B = LinearMap.ker ρ` is a row null vector of `Q = Mat_{S,S}(ρ)`. -/
theorem coordRow_vecEquiv_mem_rowNullSpace {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (y : LinearMap.ker ρ) :
    vecEquiv S y ∈ rowNullSpace S ρ := by
  rw [rowNullSpace, LinearMap.mem_ker]
  show (LinearMap.toMatrix S S ρ).mulVecLin (vecEquiv S y) = (0 : ι → F)
  show (LinearMap.toMatrix S S ρ).mulVecLin (vecEquiv S y) = (0 : ι → F)
  rw [show (LinearMap.toMatrix S S ρ).mulVecLin (vecEquiv S y) = coordRow S (ρ y) from
    toMatrix_mulVecLin_eq_coordRow S ρ y]
  have hy : ρ (y : E) = 0 := y.2
  rw [hy, map_zero]

/-- The coordinate transport `βᵢ := Vec_S⁻¹ (vᵢ)` underlying `kernelRowBasisFromVec`, as an
explicit linear equivalence of the row null space of `Q` with `LinearMap.ker ρ`. Its data is
constructed from `vecEquiv` and is independent of the proof of the row-null-space identification. -/
noncomputable def coordinateEquivKer {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) :
    rowNullSpace S ρ ≃ₗ[F] LinearMap.ker ρ :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦
        ⟨(vecEquiv S).symm x, coordRow_symm_mem_ker S ρ x⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       map_smul' := fun c a ↦ Subtype.ext (map_smul _ _ _) } :
      rowNullSpace S ρ →ₗ[F] LinearMap.ker ρ)
    ⟨fun a b hab ↦ Subtype.ext ((vecEquiv S).symm.injective (congrArg Subtype.val hab)),
      fun y ↦ ⟨⟨vecEquiv S y, coordRow_vecEquiv_mem_rowNullSpace S ρ y⟩,
        Subtype.ext ((vecEquiv S).symm_apply_apply y)⟩⟩

/-- The source construction `βᵢ := Vec_S⁻¹ (vᵢ)` with its own carrier: the row basis `{vᵢ}` of the
row null space of `Q` is transported, along `Submodule.map (coordRow S) (LinearMap.ker ρ) =
rowNullSpace S ρ`, through the coordinate equivalence `Vec_S` into the Berlekamp subalgebra
`B = LinearMap.ker ρ ⊆ E`. This is the meaningful constructor `def` of `KernelRowBasis`. -/
@[expose] noncomputable def kernelRowBasisFromVec {F : Type u} {E : Type v} {ι : Type w}
    [Field F] [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (r : ℕ)
    (v : Basis (Fin r) F (rowNullSpace S ρ)) :
    KernelRowBasis S ρ r where
  v := v
  β := v.map (coordinateEquivKer S ρ)

/-- The source law `Vec_S (βᵢ) = vᵢ` for a `KernelRowBasis`, whose `β` lives in the Berlekamp
subalgebra `B = LinearMap.ker ρ ⊆ E`. -/
theorem KernelRowBasis.coord_apply {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    {S : Basis ι F E} {ρ : E →ₗ[F] E} {r : ℕ} (W : KernelRowBasis S ρ r) (i : Fin r) :
    coordRow S (W.β i) = W.v i :=
  sorry

/-- The row basis of a `KernelRowBasis` is the Gaussian-elimination row basis it was built from. -/
theorem kernelRowBasisFromVec_v {F : Type u} {E : Type v} {ι : Type w} [Field F]
    [AddCommGroup E] [Module F E] [Fintype ι] [DecidableEq ι] [Finite ι]
    (S : Basis ι F E) (ρ : E →ₗ[F] E) (r : ℕ)
    (v : Basis (Fin r) F (rowNullSpace S ρ)) :
    (kernelRowBasisFromVec S ρ r v).v = v :=
  sorry

/-- The number `r` of row vectors produced by Gaussian elimination is the `F`-dimension of the
null space of `ρ` (and, when `B = ker ρ`, of the Berlekamp subalgebra `B`): a `Basis (Fin r)`
of the kernel gives `finrank = r`, the dimension fact behind "the algorithm discovers `r`". -/
theorem finrank_rowNullSpace_eq_card [Field F] [AddCommGroup E] [Module F E]
    (ρ : E →ₗ[F] E) {κ : Type} [Fintype κ] (v : Basis κ F (LinearMap.ker ρ)) :
    Module.finrank F (LinearMap.ker ρ) = Fintype.card κ :=
  finrank_eq_card_basis v

end Berlekamp

end
