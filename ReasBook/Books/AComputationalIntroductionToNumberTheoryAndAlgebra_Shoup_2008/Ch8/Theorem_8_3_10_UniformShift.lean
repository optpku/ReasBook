/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_2_UniformPushforward

/-!
# Translation invariance of the uniform distribution on a finite additive group

Reusable primitive behind Theorem 8.3.10 of §8.3: pushing the uniform distribution on a finite
additive group `G` forward along the translation `w ↦ w + c` leaves it unchanged. Later items
(one-time-pad arguments, hash families, fiber computations) can import this module directly instead
of the full source-facing item file.
-/

open MeasureTheory ProbabilityTheory

universe v

@[expose] public section

namespace PMF

/-- Translation by `c` of the uniform distribution on a finite additive group `G` is again the
uniform distribution: `map (fun w ↦ w + c) (uniformOfFintype G) = uniformOfFintype G`. -/
theorem uniformOfFintype_map_addRight {G : Type v} [AddCommGroup G] [Fintype G] [Nonempty G]
    (c : G) :
    PMF.map (fun w ↦ w + c) (PMF.uniformOfFintype G) = PMF.uniformOfFintype G := sorry

end PMF

end
