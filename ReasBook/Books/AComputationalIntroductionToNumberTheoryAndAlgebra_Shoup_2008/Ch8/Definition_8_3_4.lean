/-
Authors: Yankun Wang
-/

module

import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1_Regular

/-!
# Definition 8.3.4

For finite sets `S` and `T`, a function `f : S → T` is a **regular function** if every element in
the image `Set.range f` has the same number of pre-images under `f`, i.e. the fiber cardinality
`(f ⁻¹' {t}).ncard` is constant over `t ∈ Set.range f`.

The canonical owner is the project predicate `Function.Regular`
(`Ch8/Proposition_8_3_1_Regular.lean`), with its surjective companion
`Function.regular_iff_of_surjective` recovering the global equal-fiber-cardinality form.
-/

-- Definition 8.3.4: `Function.Regular f` states that every `t ∈ Set.range f` has the same number
-- `(f ⁻¹' {t}).ncard` of pre-images under `f`.
#check @Function.Regular
-- Definition 8.3.4 (surjective form): for surjective `f`, `Regular f` is equivalent to equal fiber
-- cardinalities over all `t, t' : T`.
#check @Function.regular_iff_of_surjective
