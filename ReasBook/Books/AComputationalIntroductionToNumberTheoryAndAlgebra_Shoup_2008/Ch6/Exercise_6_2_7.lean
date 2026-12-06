/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Finsupp.MapSharp

/-!
# Exercise 6.2.7: `Map#(I, G)` as a subgroup of `Map(I, G)`

Shoup, Exercise 6.14 (labelled Exercise 6.2.7 here): for a set `I` and an abelian group `G`, the set

  `Map#(I, G) := {f : I → G | f i ≠ 0_G for at most finitely many i ∈ I}`

is a subgroup of the group `Map(I, G)` of all functions `I → G`.

Translation: `Map#(I, G)` is literally mathlib's finitely supported function type `I →₀ G`, whose
embedding `Map#(I, G) ↪ Map(I, G)` is the canonical additive homomorphism `Finsupp.coeFnAddHom`.
Hence `Map#(I, G)` is the carrier of the bundled subgroup
`Ch6.Exercise_6_2_7.mapSharpSubgroup I G : AddSubgroup (I → G)`, and the subgroup structure is
delivered by mathlib rather than re-derived. The reusable owner lives in
`ReasLib/Algebra/Finsupp/MapSharp.lean`; this file keeps the labeled source-facing entry as a thin
check against that owner.
-/

public section

universe u v

namespace Ch6

/- Exercise 6.2.7: for a set `I` and an abelian group `G`, `Map#(I, G)` — the functions `f : I → G`
that are nonzero at at most finitely many indices — is a subgroup of `Map(I, G)`, realized as the
bundled subgroup `Ch6.Exercise_6_2_7.mapSharpSubgroup I G` of `I → G`. -/
#check (Ch6.Exercise_6_2_7.mapSharpSubgroup :
  (I : Type u) → (G : Type v) → [AddCommGroup G] → AddSubgroup (I → G))

end Ch6

end
