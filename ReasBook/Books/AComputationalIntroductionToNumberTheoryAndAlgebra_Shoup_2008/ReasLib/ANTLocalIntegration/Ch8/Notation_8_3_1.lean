/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Data.Set.Image

/-!
# Notation 8.3.1

For a random variable `X : Ω → S` (a plain function on the sample space) and any predicate
`φ : S → Prop`, the source writes `φ(X)` for the event `{ω ∈ Ω : φ (X ω)}`; this is
`ProbabilityTheory.preimage_rvImage X φ`. The source's `X(Ω) = {X(ω) : ω ∈ Ω}` is the ordinary
function-theoretic image, owned here as `ProbabilityTheory.rvImage X := Set.range X` with
`rvImage_eq_image_univ : rvImage X = X '' univ`.

The closing prose that properties of a random variable are always read relative to an (implicit)
probability distribution is context for later quantitative statements; it is not a mathematical
claim of this notation item. The canonical set-image API is reused from `Set` and only checked.
-/

open ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

/-- Notation 8.3.1 (1): for a random variable `X : Ω → S` and a predicate `φ` on `S`, `φ(X)` is
the event `{ω ∈ Ω : φ (X ω)}`, i.e. the preimage `X ⁻¹' {s | φ s}`. -/
def preimage_rvImage {Ω : Type u_1} {S : Type u_2} (X : Ω → S) (φ : S → Prop) : Set Ω :=
  X ⁻¹' {s | φ s}

/-- Membership form of the event `φ(X)`: `ω` lies in `preimage_rvImage X φ` exactly when
`φ (X ω)` holds. -/
theorem mem_preimage_rvImage_iff {Ω : Type u_1} {S : Type u_2} (X : Ω → S) (φ : S → Prop)
    (ω : Ω) : ω ∈ preimage_rvImage X φ ↔ φ (X ω) := sorry

/-- Notation 8.3.1 (2): the image of a random variable `X : Ω → S` in the usual
function-theoretic sense, the set `{X ω : ω ∈ Ω}` of values it takes. -/
def rvImage {Ω : Type u_1} {S : Type u_2} (X : Ω → S) : Set S := Set.range X

/-- Membership form of the image: `s ∈ rvImage X` exactly when `s = X ω` for some sample point
`ω : Ω`. -/
theorem mem_rvImage_iff {Ω : Type u_1} {S : Type u_2} (X : Ω → S) (s : S) :
    s ∈ rvImage X ↔ ∃ ω, X ω = s := sorry

/-- Notation 8.3.1 (2), image form: the image of `X` is the function-theoretic image
`X '' Set.univ = {X ω : ω ∈ Ω}` of the whole sample space. -/
theorem rvImage_eq_image_univ {Ω : Type u_1} {S : Type u_2} (X : Ω → S) :
    rvImage X = X '' Set.univ := sorry

/-- The event "`X = s`" of Definition 8.3.1 is the special case `φ(X)` of the predicate event
for the predicate `fun t ↦ t = s`. -/
theorem preimage_rvImage_eq_rvEvent {Ω : Type u_1} {S : Type u_2} (X : Ω → S) (s : S) :
    preimage_rvImage X (fun t ↦ t = s) = rvEvent X s := sorry

end ProbabilityTheory

-- Notation 8.3.1 (canonical set-image owners reused above)
#check @Set.image
#check @Set.mem_image
#check @Set.image_univ
#check @Set.range_eq_iff
#check @rvEvent
#check @mem_rvEvent_iff
