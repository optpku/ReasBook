/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Exercise 7.6.15: ideals under a surjective ring homomorphism

Shoup, §7.4 Ring homomorphisms and isomorphisms (Exercise 7.38 / Shoup 7.60, source line ~11285).
Let `ρ : R ⟶ R′` be a surjective ring homomorphism. Write `𝒮` for the set of all ideals of `R`
that contain `Ker ρ`, and `𝒮′` for the set of all ideals of `R′`. The source asks to show:

> the sets `𝒮` and `𝒮′` are in one-to-one correspondence via the map sending `I ∈ 𝒮` to
> `ρ(I) ∈ 𝒮′`; moreover, under this correspondence prime ideals of `𝒮` correspond to prime ideals
> of `𝒮′`, and maximal ideals of `𝒮` correspond to maximal ideals of `𝒮′`.

These three claims are exactly the content of mathlib's ideal-correspondence API for a surjective
ring homomorphism: the canonical order isomorphism `Ideal.relIsoOfSurjective f hf` between
`Ideal R′` and the ideals of `R` above `Ker f`, together with the prime/maximal transport lemmas
`Ideal.map_isPrime_of_surjective`, `Ideal.IsPrime.comap`,
`Ideal.IsMaximal.map_of_surjective_of_ker_le`, and `Ideal.comap_isMaximal_of_surjective`.
Following the decision ladder the reusable mathematical owner stays mathlib's
`Ideal.relIsoOfSurjective`; the three labeled source-facing entries below are thin bridges exposing
the textbook wordings as atomic statements (clause suffixes `(1)`, `(2)`, `(3)`), and the
`#check` block at the end records the canonical API. The source side condition "`I` contains
`Ker ρ`" is expressed as the membership condition `RingHom.ker f ≤ I`, equivalently
`Ideal.comap f ⊥ ≤ I` by `RingHom.ker_eq_comap_bot`. Bridge bodies are `:= sorry`: this is the
statement stage.
-/

public section

universe u

namespace Ch7

/-- **Exercise 7.6.15 (1)**. The sets `𝒮` (ideals of `R` containing `Ker ρ`) and `𝒮′` (all ideals
of `R′`) are in one-to-one correspondence via `ρ(I)`; that is, the map `I ↦ Ideal.map f I` is a
bijection from `{I : Ideal R // RingHom.ker f ≤ I}` onto `Ideal R′`. The canonical bundled owner of
this correspondence is the order isomorphism `Ideal.relIsoOfSurjective f hf` between `Ideal R′` and
the ideals of `R` above `Ideal.comap f ⊥`. -/
theorem exercise_7_6_15_ideal_correspondence {R : Type u} {R' : Type u} [CommRing R] [CommRing R']
    (f : R →+* R') (hf : Function.Surjective f) :
    Function.Bijective (fun I : {I : Ideal R // RingHom.ker f ≤ I} ↦ Ideal.map f I.1) :=
  sorry

/-- **Exercise 7.6.15 (2)**. Under the correspondence, a prime ideal of `R` containing `Ker ρ`
corresponds to a prime ideal of `R′`: for `I` with `RingHom.ker f ≤ I`, `I` is prime if and only if
`Ideal.map f I` is prime. -/
theorem exercise_7_6_15_prime_correspondence {R : Type u} {R' : Type u} [CommRing R] [CommRing R']
    (f : R →+* R') (hf : Function.Surjective f) {I : Ideal R} (hk : RingHom.ker f ≤ I) :
    I.IsPrime ↔ (I.map f).IsPrime :=
  sorry

/-- **Exercise 7.6.15 (3)**. Under the correspondence, a maximal ideal of `R` containing `Ker ρ`
corresponds to a maximal ideal of `R′`: for `m` with `RingHom.ker f ≤ m`, `m` is maximal if and
only if `Ideal.map f m` is maximal. -/
theorem exercise_7_6_15_maximal_correspondence {R : Type u} {R' : Type u} [CommRing R] [CommRing R']
    (f : R →+* R') (hf : Function.Surjective f) {m : Ideal R} (hk : RingHom.ker f ≤ m) :
    m.IsMaximal ↔ (m.map f).IsMaximal :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.6.15, plus the source-facing bridge declarations.
#check @Ideal.relIsoOfSurjective
#check @Ideal.map_comap_of_surjective
#check @Ideal.comap_map_of_surjective'
#check @Ideal.map_isPrime_of_surjective
#check @Ideal.comap_isMaximal_of_surjective
#check @Ideal.IsMaximal.map_of_surjective_of_ker_le
#check @RingHom.ker_eq_comap_bot
#check @Ideal.IsPrime
#check @Ideal.IsMaximal
#check @Ch7.exercise_7_6_15_ideal_correspondence
#check @Ch7.exercise_7_6_15_prime_correspondence
#check @Ch7.exercise_7_6_15_maximal_correspondence
