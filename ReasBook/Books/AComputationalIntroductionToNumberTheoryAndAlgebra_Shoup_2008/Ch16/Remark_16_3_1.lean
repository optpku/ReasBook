/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_3_1_FixedPoints
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

/-!
# Remark 16.3.1

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*):

> The following theorem isolates an important subalgebra associated with any `R`-algebra
> homomorphism `ρ : E ⟶ E`.

This remark names the object studied by Theorem 16.6: for an `R`-algebra `E` and an `R`-algebra
endomorphism `ρ : E →ₐ[R] E`, the subalgebra `S` of `E` fixed by `ρ`, whose carrier is the set
`{α ∈ E : ρ α = α}`.

`AlgHom.fixedSubalgebra ρ` exposes that object. Since the set `{α | ρ α = α}` is precisely the
equalizer of `ρ` with the identity `AlgHom.id R E`, the definition delegates to the canonical
mathlib owner `AlgHom.equalizer ρ (AlgHom.id R E)` rather than introducing a competing `Subalgebra`
producer. The membership companion `AlgHom.mem_fixedSubalgebra` recovers the source set `S`, the
normal form `AlgHom.fixedSubalgebra_eq_equalizer` separates the source name from that owner, and
`AlgHom.fixedSubalgebra_toSubmodule` bridges to the module-level owner
`LinearMap.fixedSubmodule`.
-/

#check @AlgHom.equalizer
#check @AlgHom.mem_equalizer
#check @AlgHom.equalizer_toSubmodule
#check @LinearMap.fixedSubmodule
#check @LinearMap.mem_fixedSubmodule_iff
