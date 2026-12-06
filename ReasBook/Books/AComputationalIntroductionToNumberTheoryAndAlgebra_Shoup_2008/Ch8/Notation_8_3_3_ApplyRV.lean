/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_2_Tuple
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution

/-!
# Function of random variables

For a family `X : (i : ι) → Ω → S i` of random variables, a function
`f : ((i : ι) → S i) → T` and a sample point `ω`, the composite random variable
`f(X₁, …, Xₙ)` takes the value `f (X₁ ω, …, Xₙ ω)`. This is the reusable owner behind
Notation 8.3.3: `applyRV f X : Ω → T` is defined concretely as the plain composition of `f`
with the tuple random variable `rvFamily X`, so its law under `p : PMF Ω` is
`rvDist (applyRV f X) p`. The source's `f : S 1 × ⋯ × S n → T` is the case `ι = Fin n` with
the dependent product carried by the function space `(i : ι) → S i`.
-/

@[expose] public section

namespace ProbabilityTheory

universe uΩ uι v w

/-- `applyRV f X` is the random variable `ω ↦ f (X₁ ω, …, Xₙ ω)` obtained by applying the
function `f` to the tuple of random variables `X`; the tuple `(X i ω) i` is `rvFamily X ω`. -/
def applyRV {Ω : Type uΩ} {ι : Type uι} {S : ι → Type v} {T : Type w}
    (f : ((i : ι) → S i) → T) (X : (i : ι) → Ω → S i) : Ω → T :=
  f ∘ rvFamily X

/-- Defining equation of `applyRV`: `applyRV f X ω = f (X₁ ω, …, Xₙ ω)`. -/
theorem applyRV_def {Ω : Type uΩ} {ι : Type uι} {S : ι → Type v} {T : Type w}
    (f : ((i : ι) → S i) → T) (X : (i : ι) → Ω → S i) (ω : Ω) :
    applyRV f X ω = f (fun i ↦ X i ω) := sorry

/-- The composite random variable is the composition of `f` with the tuple random variable:
`applyRV f X = f ∘ rvFamily X`. -/
theorem applyRV_eq_comp {Ω : Type uΩ} {ι : Type uι} {S : ι → Type v} {T : Type w}
    (f : ((i : ι) → S i) → T) (X : (i : ι) → Ω → S i) :
    applyRV f X = f ∘ rvFamily X := sorry

/-- Law-level bridge: the distribution of `f(X₁, …, Xₙ)` under `p` is the pushforward under
`f` of the joint distribution of the tuple `(X₁, …, Xₙ)`. -/
theorem applyRV_map {Ω ι : Type u} {S : ι → Type u} {T : Type u}
    (f : ((i : ι) → S i) → T) (X : (i : ι) → Ω → S i) (p : PMF Ω) :
    rvDist (applyRV f X) p = (rvDist (rvFamily X) p).map f := sorry

end ProbabilityTheory
