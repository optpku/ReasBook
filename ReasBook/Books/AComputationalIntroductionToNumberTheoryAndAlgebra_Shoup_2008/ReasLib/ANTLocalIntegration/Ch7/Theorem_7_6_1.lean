/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Theorem 7.6.1: images and preimages of subrings and ideals

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 212.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 212.






Every clause is a closure assertion about a canonical mathlib construction already shipped for
`RingHom`/`Subring`/`Ideal`: the image subring `Subring.map ρ S`, the preimage subring
`Subring.comap ρ S′`, the range subring `ρ.range = Subring.map ρ ⊤`, the image ideal of the range
`Ideal.map ρ.rangeRestrict I` (with `ρ.rangeRestrict : R →+* ρ.range` the canonical surjection onto
the range, so that the ideal lives over `Im ρ` and not over all of `R′`), the preimage ideal
`Ideal.comap ρ I′`, and the kernel ideal `RingHom.ker ρ = Ideal.comap ρ ⊥`. Following the decision
ladder, the main labeled entry surface is the canonical-reuse `#check` block at the end of the file,
and the source-facing bridge declarations below name each construction and expose its membership
characterization so a later stage can cite the canonical API. The bridge bodies are `:= sorry`:
this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- **Theorem 7.6.1 (1)**. If `S` is a subring of `R`, then the image `ρ(S)` is a subring of `R′`.
The source-facing object is the canonical bundled owner `Subring.map ρ S`; its membership
characterization `y ∈ Subring.map ρ S ↔ ∃ x ∈ S, ρ x = y` says exactly `y ∈ ρ(S)`. -/
theorem theorem_7_6_1_subring_image {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (S : Subring R) (y : R') :
    y ∈ Subring.map ρ S ↔ ∃ x ∈ S, ρ x = y :=
  Subring.mem_map

/-- **Theorem 7.6.1 (2)**. In particular, setting `S := R`, the image `Im ρ` is a subring of `R′`.
The source's `Im ρ` is the canonical bundled owner `ρ.range = Subring.map ρ ⊤`, with membership
`y ∈ ρ.range ↔ ∃ x, ρ x = y`. -/
theorem theorem_7_6_1_image_range {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (y : R') :
    y ∈ ρ.range ↔ ∃ x, ρ x = y :=
  RingHom.mem_range

/-- **Theorem 7.6.1 (3)**. If `S′` is a subring of `R′`, then the preimage `ρ⁻¹(S′)` is a subring of
`R`. The source-facing object is the canonical bundled owner `Subring.comap ρ S′`, with membership
`x ∈ Subring.comap ρ S′ ↔ ρ x ∈ S′` saying exactly `x ∈ ρ⁻¹(S′)`. -/
theorem theorem_7_6_1_subring_preimage {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (S' : Subring R') (x : R) :
    x ∈ Subring.comap ρ S' ↔ ρ x ∈ S' :=
  Subring.mem_comap

/-- **Theorem 7.6.1 (4)**. If `I` is an ideal of `R`, then `ρ(I)` is an ideal of `Im ρ`. Here `Im ρ`
is the bundled range `ρ.range` and the ideal `ρ(I)` is `Ideal.map ρ.rangeRestrict I`, where
`ρ.rangeRestrict : R →+* ρ.range` is the canonical surjection onto the range; its membership
`y ∈ Ideal.map ρ.rangeRestrict I ↔ ∃ x ∈ I, ρ.rangeRestrict x = y` says exactly `y ∈ ρ(I)` inside
`Im ρ`. -/
theorem theorem_7_6_1_ideal_image {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (I : Ideal R) (y : ρ.range) :
    y ∈ Ideal.map ρ.rangeRestrict I ↔ ∃ x ∈ I, ρ.rangeRestrict x = y :=
  Ideal.mem_map_iff_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective

/-- **Theorem 7.6.1 (5)**. If `I′` is an ideal of `Im ρ`, then the preimage `ρ⁻¹(I′)` is an ideal of
`R`. An ideal of `Im ρ = ρ.range` is a bundled ideal `I' : Ideal ρ.range`, and the preimage under
`ρ` is the canonical bundled owner `Ideal.comap ρ.rangeRestrict I'`, where
`ρ.rangeRestrict : R →+* ρ.range` is the canonical surjection onto the range; its membership
`x ∈ Ideal.comap ρ.rangeRestrict I' ↔ ρ.rangeRestrict x ∈ I'` says exactly `x ∈ ρ⁻¹(I′)`. The
two-sidedness hypothesis is carried explicitly since `R` need not be commutative. -/
theorem theorem_7_6_1_ideal_preimage {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (I' : Ideal ρ.range) [I'.IsTwoSided] (x : R) :
    x ∈ Ideal.comap ρ.rangeRestrict I' ↔ ρ.rangeRestrict x ∈ I' :=
  Ideal.mem_comap

/-- **Theorem 7.6.1 (6)**. In particular, setting `I′ := {0_R′}`, the kernel `Ker ρ` is an ideal of
`R`. The source's `Ker ρ` is the canonical bundled owner `RingHom.ker ρ = Ideal.comap ρ ⊥`, with
membership `x ∈ RingHom.ker ρ ↔ ρ x = 0` saying exactly `ρ x = 0_R′`. -/
theorem theorem_7_6_1_ker {R : Type u} {R' : Type v} [Ring R] [Ring R']
    (ρ : R →+* R') (x : R) :
    x ∈ RingHom.ker ρ ↔ ρ x = 0 :=
  RingHom.mem_ker

end Ch7

end

-- Canonical mathlib owners reused by Theorem 7.6.1, plus the source-facing bridge declarations.
#check @Subring.map
#check @Subring.mem_map
#check @Subring.comap
#check @Subring.mem_comap
#check @RingHom.range
#check @RingHom.mem_range
#check @RingHom.range_eq_map
#check @RingHom.rangeRestrict
#check @RingHom.rangeRestrict_surjective
#check @Ideal.map
#check @Ideal.mem_map_iff_of_surjective
#check @Ideal.comap
#check @Ideal.mem_comap
#check @Ideal.map_le_iff_le_comap
#check @RingHom.ker
#check @RingHom.mem_ker
#check @RingHom.ker_eq_comap_bot
#check @Ch7.theorem_7_6_1_subring_image
#check @Ch7.theorem_7_6_1_image_range
#check @Ch7.theorem_7_6_1_subring_preimage
#check @Ch7.theorem_7_6_1_ideal_image
#check @Ch7.theorem_7_6_1_ideal_preimage
#check @Ch7.theorem_7_6_1_ker
