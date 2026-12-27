/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! # Proposition 10.26 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

namespace InfinitePlace

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

open scoped Classical in

noncomputable def ramificationIndex (K : Type u) (L : Type v) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : InfinitePlace K) (w : InfinitePlace L) : ℕ :=
  if w.IsRamified K then 2 else 1

def inertiaDeg (K : Type u) (L : Type v) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : InfinitePlace K) (w : InfinitePlace L) : ℕ :=
  1

variable {v : InfinitePlace K}

/-- The ramification index of an infinite place is `2` in the complex-over-real case. -/
theorem ramificationIndex_eq_two {w : InfinitePlace L} (h : w.IsComplex)
    (hv : (w.comap (algebraMap K L)).IsReal) :
    ramificationIndex K L v w = 2 := by simp [ramificationIndex, isRamified_iff.mpr ⟨h, hv⟩]

/-- The ramification index of an infinite place is `1` in every other case. -/
theorem ramificationIndex_eq_one {w : InfinitePlace L}
    (h : ¬ (w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal)) :
    ramificationIndex K L v w = 1 := by simp [ramificationIndex, isRamified_iff, h]

/-- The residue class degree of an infinite place is `1` in all cases. -/
theorem inertiaDeg_eq_one {w : InfinitePlace L} : inertiaDeg K L v w = 1 := rfl

/-- The infinite places of `L` above `v` are exactly those restricting to `v` along
`algebraMap K L`. -/
theorem mem_placesOver_iff {w : InfinitePlace L} :
    w ∈ placesOver L v ↔ w.comap (algebraMap K L) = v := by
  constructor
  · intro H
    letI : w.1.LiesOver v.1 := H
    exact LiesOver.comap_eq w v
  · intro H
    exact ⟨congrArg Subtype.val H⟩

theorem sum_ramificationIndex_mul_inertiaDeg (v : InfinitePlace K) :
    ∑ w : InfinitePlace L, (placesOver L v).indicator
        (fun w ↦ ramificationIndex K L v w * inertiaDeg K L v w) w = Module.finrank K L := by
  classical
  have hid (w : InfinitePlace L) :
      (placesOver L v).indicator (fun w => ramificationIndex K L v w * inertiaDeg K L v w) w =
        (if w ∈ unramifiedPlacesOver L v then 1 else 0) +
          2 * (if w ∈ ramifiedPlacesOver L v then 1 else 0) := by
    by_cases hh : w.1.LiesOver v.1 <;> by_cases hu : w.IsUnramified K <;>
      simp [Set.indicator, placesOver, unramifiedPlacesOver, ramifiedPlacesOver,
        ramificationIndex, inertiaDeg, IsRamified, hh, hu]
  simp_rw [hid]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [Finset.sum_boole, Set.filter_mem_univ_eq_toFinset,
    Set.ncard_eq_toFinset_card', Nat.cast_id] using unramifedPlacesOver_ncard_add_eq_finrank L v

end InfinitePlace

end NumberField
