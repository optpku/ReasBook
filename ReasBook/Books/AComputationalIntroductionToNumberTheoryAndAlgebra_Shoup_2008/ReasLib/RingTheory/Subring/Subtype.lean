/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Subrings of a subtype subring

For a subring `S` of a ring `R`, the inclusion `Subring.subtype S : S →+* R` transports bundled
subrings of `S` into bundled subrings of `R`. The image of `T : Subring S` is the subring of `R`
with the same elements read through the inclusion, and every subring `U` of `R` contained in `S`
arises this way; pulling an image back along the inclusion recovers the original subring.
-/

public section

universe u

namespace ReasLib

/-- For a subring `S` of a ring `R`, a subring `U` of `R` is the image under the inclusion
`Subring.subtype S : S →+* R` of some subring of `S` if and only if `U ≤ S`. -/
theorem exists_subring_image_subtype_iff {R : Type u} [Ring R] (S U : Subring R) :
    (∃ T : Subring S, U = Subring.map (Subring.subtype S) T) ↔ U ≤ S :=
  sorry

/-- For a subring `S` of a ring `R` and a subring `T` of `S`, an element `x : S` lies in the image
`Subring.map (Subring.subtype S) T` of `T` in `R` if and only if `x ∈ T`. -/
theorem mem_map_subtype_iff {R : Type u} [Ring R] (S : Subring R) (T : Subring S) (x : S) :
    (x : R) ∈ (Subring.map (Subring.subtype S) T : Subring R) ↔ x ∈ T :=
  sorry

/-- Pulling back along the inclusion `Subring.subtype S : S →+* R` the image of a subring
`T : Subring S` recovers `T`. -/
theorem comap_map_subtype {R : Type u} [Ring R] (S : Subring R) (T : Subring S) :
    Subring.comap (Subring.subtype S) (Subring.map (Subring.subtype S) T) = T :=
  sorry

end ReasLib

end
