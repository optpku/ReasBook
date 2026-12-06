/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.NatInt

/-!
# Example 13.1.6: every abelian group is a `ℤ`-module

Example 13.1.6: any abelian group `G`, written additively, can be viewed as a `ℤ`-module,
with scalar multiplication defined in terms of the usual integer multiplication map, i.e.
`n • x` is the `n`-fold integer multiple of `x`.

Mathlib owns this as the canonical instance `AddCommGroup.toIntModule : Module ℤ G`, whose
scalar action is `zsmul`. The labelled checks below identify that instance and the
identification of its scalar action with integer multiples.
-/

universe u

-- Example 13.1.6 (1). The canonical `ℤ`-module structure on an abelian group.
#check @AddCommGroup.toIntModule

-- Example 13.1.6 (2). The scalar action of the canonical `ℤ`-module structure is the
-- usual integer multiple map: `(n : ℤ) • b = n • b`.
#check @Int.cast_smul_eq_zsmul

-- Example 13.1.6 (3). Any abelian group `G` may be viewed as a `ℤ`-module.
example (G : Type u) [AddCommGroup G] : Module ℤ G :=
  inferInstance
