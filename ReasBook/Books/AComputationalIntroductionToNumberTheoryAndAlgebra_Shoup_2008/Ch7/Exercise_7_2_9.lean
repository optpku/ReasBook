/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.Subring.Subtype

/-!
# Exercise 7.2.9: subrings of a subring

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 193.


The source's ambient notion "subring" is Definition 7.8, formalized in this project as
mathlib's bundled `Subring R`. The bundled reading of the exercise lives in
`ReasLib.RingTheory.Subring.Subtype`: a subring `U` of `R` is contained in `S` exactly when it is
the image of a subring of `S` under the inclusion `Subring.subtype S : S →+* R`, with the
pointwise membership bridge `ReasLib.mem_map_subtype_iff` and the pullback identity
`ReasLib.comap_map_subtype`.
-/

public section

universe u

namespace Ch7

/- Exercise 7.2.9: let `S` be a subring of a ring `R`. Then a subring `U` of `R` lies in `S`,
i.e. `U ≤ S`, if and only if `U` is the image under the inclusion
`Subring.subtype S : S →+* R` of a subring of `S`. -/
#check (ReasLib.exists_subring_image_subtype_iff :
  ∀ {R : Type u} [Ring R] (S U : Subring R),
    (∃ T : Subring S, U = Subring.map (Subring.subtype S) T) ↔ U ≤ S)

/- Exercise 7.2.9 (membership): for a subring `T` of `S`, an element `x : S` lies in the image
of `T` in `R` exactly when `x ∈ T`. -/
#check (ReasLib.mem_map_subtype_iff :
  ∀ {R : Type u} [Ring R] (S : Subring R) (T : Subring S) (x : S),
    (x : R) ∈ (Subring.map (Subring.subtype S) T : Subring R) ↔ x ∈ T)

/- Exercise 7.2.9 (pullback): pulling the image of a subring `T` of `S` back along the
inclusion recovers `T`. -/
#check (ReasLib.comap_map_subtype :
  ∀ {R : Type u} [Ring R] (S : Subring R) (T : Subring S),
    Subring.comap (Subring.subtype S) (Subring.map (Subring.subtype S) T) = T)

end Ch7

end
