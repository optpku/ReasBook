/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Analysis.Normed.Module.Ray

/-!
# The positive-scalar relation on the punctured plane

Reusable primitive owner behind Exercise 2.1.2. On the punctured plane `S = (ℝ × ℝ) \ {(0, 0)}`
the source declares

`(x, y) ∼ (x', y')` if there is a real number `c > 0` with `(x, y) = (c x', c y')`.

The relation itself is a plain `Prop`-valued predicate on the ambient carrier `ℝ × ℝ`
(`Ch2.Proportional`); it is written in the canonical module `smul` form `p = c • q`, which on
`ℝ × ℝ` is exactly the source's coordinate equation `(x, y) = (c x', c y')`. The canonical
equivalence classes are mathlib's rays `Module.Ray ℝ (ℝ × ℝ)`, aliased as `Ch2.Ray`, with
`Ch2.rayOfPunctured` the class of a point of `S` and `Ch2.proportional_iff_ray_eq` the bridge
between the source predicate and equality of classes.
-/

public section

namespace Ch2

/-- Two points `p q` of the punctured plane `S = (ℝ × ℝ) \ {(0, 0)}` are
proportional when there is a real number `c > 0` with `p = c • q`; on `ℝ × ℝ` this is the
source relation `(x, y) ∼ (x', y')` given by `(x, y) = (c x', c y')` for some `c > 0`. The
origin exclusion lives on the subtype `S` and is deliberately not part of this ambient
relation. -/
@[expose] def Proportional (p q : ℝ × ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ p = c • q

/-- The defining specification of `Ch2.Proportional`: proportionality of `p` and `q` is exactly
the existence of a strictly positive scalar `c` with `p = c • q`. -/
theorem proportional_iff_exists_smul (p q : ℝ × ℝ) :
    Proportional p q ↔ ∃ c : ℝ, 0 < c ∧ p = c • q :=
  Iff.rfl

/-- The source's coordinate form of the relation: `(x, y)` and `(x', y')` are proportional exactly
when there is `c > 0` with `x = c * x'` and `y = c * y'`. -/
theorem proportional_coordinates (p q : ℝ × ℝ) :
    Proportional p q ↔ ∃ c : ℝ, 0 < c ∧ p.1 = c * q.1 ∧ p.2 = c * q.2 :=
  sorry

/-- The punctured plane `S = (ℝ × ℝ) \ {(0, 0)}` on which the source's relation `∼` lives: the
subtype of points of `ℝ × ℝ` that are not the origin. -/
@[expose] def puncturedPlane : Set (ℝ × ℝ) :=
  {p | p ≠ (0, 0)}

/-- The source set `S = (ℝ × ℝ) \ {(0, 0)}` as a type: the subtype of points of the punctured
plane. This is the public carrier spelling for the source's relation and equivalence classes. -/
abbrev PuncturedPlane := {p : ℝ × ℝ // p ∈ puncturedPlane}

/-- Membership in the punctured plane: `p ∈ Ch2.puncturedPlane` exactly when `p` differs from the
origin `(0, 0)`. -/
theorem mem_puncturedPlane {p : ℝ × ℝ} : p ∈ puncturedPlane ↔ p ≠ (0, 0) :=
  Iff.rfl

/-- A point of `Ch2.PuncturedPlane` differs from the origin. -/
theorem PuncturedPlane.ne_origin (p : PuncturedPlane) : p.1 ≠ (0, 0) :=
  mem_puncturedPlane.mp p.2

/-- The origin is not a point of the punctured plane, so `Ch2.puncturedPlane` recovers the source's
exclusion `(0, 0) ∉ S`. -/
theorem origin_notMem_puncturedPlane : (0, 0) ∉ puncturedPlane :=
  fun h ↦ h rfl

/-- The positive-scalar relation on the punctured plane as a `Setoid`. Its `iseqv` field is exactly
the equivalence-relation statement of the source, proved in the item file as
`Ch2.proportional_isEquivalence`. -/
noncomputable def proportionalSetoid : Setoid PuncturedPlane :=
  { r := fun p q ↦ Proportional p.1 q.1
    iseqv := by
      refine ⟨fun p ↦ ⟨1, one_pos, by simp⟩, fun {p q} h ↦ ?_, fun {p q r} hpq hqr ↦ ?_⟩
      · sorry
      · sorry }

/-- The positive-scalar relation on the punctured plane is mathlib's `SameRay ℝ` on the underlying
coordinates. The nonzero hypotheses are automatic on the punctured plane, whereas `SameRay ℝ`
itself would also hold against the origin. -/
theorem proportional_iff_sameRay {p q : PuncturedPlane} :
    Proportional p.1 q.1 ↔ SameRay ℝ (p : ℝ × ℝ) (q : ℝ × ℝ) :=
  sorry

/-- The rays (positive-scalar equivalence classes) of `ℝ × ℝ`, mathlib's `Module.Ray ℝ (ℝ × ℝ)`,
which are the equivalence classes of the source relation on the punctured plane. -/
abbrev Ray := Module.Ray ℝ (ℝ × ℝ)

/-- The class of a point of the punctured plane, using its explicit nonzero witness. -/
noncomputable def rayOfPunctured (p : PuncturedPlane) : Ray :=
  rayOfNeZero ℝ (p : ℝ × ℝ) p.ne_origin

/-- The source relation coincides with equality of the associated ray classes. -/
theorem proportional_iff_ray_eq {p q : PuncturedPlane} :
    Proportional p.1 q.1 ↔ rayOfPunctured p = rayOfPunctured q :=
  sorry

end Ch2
