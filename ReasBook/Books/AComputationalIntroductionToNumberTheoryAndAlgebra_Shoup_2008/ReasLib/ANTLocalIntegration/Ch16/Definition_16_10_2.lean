/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Definition 16.10.2: finite and infinite extensions, and the degree of an extension

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 458.





Following Definition 16.10.1, an extension field of `F` is a field `E` together with the natural
embedding `algebraMap F E` of `[Algebra F E]`. Mathlib already owns the underlying notions:
`FiniteDimensional F E` for "finite dimensional `F`-vector space" and `Module.finrank F E` for
`dim_F(E)`. The declarations below are thin source-facing bridges to that API; no new
mathematical owner is introduced.
-/

@[expose] public section

universe u

namespace Ch16

/-- **Definition 16.10.2**: let `E` be an extension field of a field `F` (so `E` is an
`F`-algebra via the inclusion `algebraMap F E`). Then `E` is called a finite extension of `F`
if `E` is a finite dimensional `F`-vector space, i.e. `FiniteDimensional F E`. -/
abbrev FiniteExtension (E F : Type u) [Field F] [Field E] [Algebra F E] : Prop :=
  FiniteDimensional F E

/-- **Definition 16.10.2**: the degree (over `F`) of the extension `E` of `F`, written `(E : F)`
in the source, is the dimension `dim_F(E)` of `E` as an `F`-vector space, i.e.
`Module.finrank F E`. -/
noncomputable def degree (E F : Type u) [Field F] [Field E] [Algebra F E] : ℕ :=
  Module.finrank F E

/-- **Definition 16.10.2**: let `E` be an extension field of a field `F`. If `E` is *not* a
finite dimensional `F`-vector space, we say that `E` is an infinite extension of `F`. -/
abbrev InfiniteExtension (E F : Type u) [Field F] [Field E] [Algebra F E] : Prop :=
  ¬ FiniteDimensional F E

/-- The source-faced predicate `FiniteExtension E F` is exactly finite dimensionality of `E` over
`F`. -/
theorem finiteExtension_iff (E F : Type u) [Field F] [Field E] [Algebra F E] :
    FiniteExtension E F ↔ FiniteDimensional F E :=
  sorry

/-- The source-faced predicate `InfiniteExtension E F` is exactly the negation of finite
dimensionality of `E` over `F`. -/
theorem infiniteExtension_iff (E F : Type u) [Field F] [Field E] [Algebra F E] :
    InfiniteExtension E F ↔ ¬ FiniteDimensional F E :=
  sorry

/-- An extension is either finite or infinite. -/
theorem finiteExtension_or_infiniteExtension (E F : Type u) [Field F] [Field E]
    [Algebra F E] : FiniteExtension E F ∨ InfiniteExtension E F :=
  sorry

/-- The degree of the extension `E` of `F` is the `F`-dimension `dim_F(E)` of `E`. -/
theorem degree_def (E F : Type u) [Field F] [Field E] [Algebra F E] :
    degree E F = Module.finrank F E :=
  sorry

end Ch16
