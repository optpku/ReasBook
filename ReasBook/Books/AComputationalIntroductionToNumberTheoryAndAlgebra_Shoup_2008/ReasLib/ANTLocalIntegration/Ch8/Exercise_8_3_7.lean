/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_7_JointLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw

/-!
# Exercise 8.3.7 — shift-invariance of the joint law of two uniform `Z_2` variables

Let `X` and `Y` be random variables each uniformly distributed over `Z_2`, not necessarily
independent. The source claims that the distribution of `(X, Y)` is the same as the distribution of
`(X + 1, Y + 1)`. The distribution of the pair is the joint law `jointLaw μ X Y` owned in
`Ch8.Exercise_8_3_7_JointLaw`, the shifted pair is governed by the diagonal shift `shiftZMod2`, and
"uniformly distributed over `Z_2`" is the law `uniformZMod2 = uniformOn Set.univ`.

* `Exercise 8.3.7`: the main labeled claim, `jointLaw μ X Y = (jointLaw μ X Y).map shiftZMod2`,
  under the two uniform-marginal hypotheses (no independence is assumed).
* `jointLaw_apply_pair_eq`: the point-mass bridge exposing the equality at the four product points.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Exercise 8.3.7: if `X` and `Y` are random variables each uniformly distributed over `Z_2`
(but not necessarily independent), then the distribution of `(X, Y)` equals the distribution of the
shifted pair `(X + 1, Y + 1)`, i.e. `jointLaw μ X Y = (jointLaw μ X Y).map shiftZMod2`. -/
theorem jointLaw_eq_shift_jointLaw {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ZMod 2}
    (hX : HasLaw X uniformZMod2 μ) (hY : HasLaw Y uniformZMod2 μ) :
    jointLaw μ X Y = (jointLaw μ X Y).map shiftZMod2 := sorry

/-- Point-mass bridge for Exercise 8.3.7: for `X, Y` uniformly distributed over `Z_2`, the joint
law of `(X, Y)` assigns the same mass to each outcome `(a, b)` as to the shifted outcome
`(a + 1, b + 1)`. This exposes the measure equality of the main claim at the four product points of
`ZMod 2 × ZMod 2`. -/
theorem jointLaw_apply_pair_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ZMod 2}
    (hX : HasLaw X uniformZMod2 μ) (hY : HasLaw Y uniformZMod2 μ) (a b : ZMod 2) :
    jointLaw μ X Y ({(a, b)} : Set (ZMod 2 × ZMod 2)) =
      jointLaw μ X Y ({(a + 1, b + 1)} : Set (ZMod 2 × ZMod 2)) := sorry

end ProbabilityTheory

/-! Canonical mathlib/Chapter-8 owners reused by this item:
* `ProbabilityTheory.uniformZMod2` (this item's uniform owner of `uniformOn Set.univ` on `Z_2`);
* `ProbabilityTheory.HasLaw`, owning "`X` uniformly distributed over `Z_2`" as
  `μ.map X = uniformZMod2`;
* `ProbabilityTheory.jointLaw`, owning the distribution of the pair `(X, Y)`;
* `ProbabilityTheory.shiftZMod2`, owning the shifted pair `(X + 1, Y + 1)`. -/

#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.HasLaw
#check @MeasureTheory.Measure.map_map
#check @MeasureTheory.Measure.snd_map_prodMk
