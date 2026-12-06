/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Remark 13.5.4: dimension as a conservation law

Shoup, **Remark 13.5.4**: Theorem 13.5.11 (Theorem 13.28) may be read as a "law of
conservation" for dimension --- any "dimensionality" going into a linear map `ρ` that is
not "lost" to the kernel of `ρ` must show up in the image of `ρ`.

In Lean the identity is `dim_F V = dim_F (Ker f) + dim_F (Im f)`, with `dim_F` the finrank
`Module.finrank F` and `Ker f`, `Im f` the canonical submodules `LinearMap.ker f` and
`LinearMap.range f`. The remark introduces no new object; its content is exactly the
canonical owner `LinearMap.finrank_range_add_finrank_ker`, checked below.
-/

public section

variable {F V V' : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup V'] [Module F V'] (f : V →ₗ[F] V')

/-
Remark 13.5.4: the rank–nullity identity of Theorem 13.5.11 read as a conservation law for
dimension. Dimensionality entering `f : V →ₗ[F] V'` that is not lost to the kernel appears in
the image, so `dim_F V` is the sum of `dim_F (Im f)` and `dim_F (Ker f)`.

Here `Module.finrank F` is the source's `dim_F`, `LinearMap.range f` is `Im ρ`, and
`LinearMap.ker f` is `Ker ρ`. The two summands commute, so the canonical identity is checked
with the image and kernel terms on the left-hand side.
-/
#check (LinearMap.finrank_range_add_finrank_ker f :
  Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) = Module.finrank F V)

end
