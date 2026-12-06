/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_1_StepFunction
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Definition 11.5.1 (§11.2.5): the step function `H` of the square-root-time algorithm

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 351.




Formalization map. The source's new datum is the composite endofunction `H`. Its reusable primitive
owner, the concrete `def` `DiscreteLog.stepFunction`, lives in the sibling foundation module
`Ch11.Definition_11_5_1_StepFunction`, where the source's subgroup `G ≤ Z_p^*` is an arbitrary
`Subgroup` `H` of an ambient commutative group `G`, the generator's containment `γ ∈ G` is the
hypothesis `hγ`, the source's element `α ∈ G` is carried by the type of `α`, and the codomain
`{0, …, q − 1}` of `F` is `Fin q`. This file holds the labeled source-facing entry, its ordinary
companion bundle (the normal-form `_apply` lemma, the ambient-value `_coe` bridge recovering
`β·α·γ^{F(β)}` literally in the ambient group, and the membership lemma for the exponent factor),
and canonical-reuse anchors for the subgroup, order, and coercion API.

The source's surrounding setup hypotheses (`p` prime, `q` prime dividing `p − 1`, `orderOf γ = q`)
are properties of the §11.2.5 setting and are not part of `H`'s definition; they stay as hypotheses
at each use site and are recorded by the companion setup theorems below. Statements only; every
deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Definition 11.5.1 (§11.2.5): the source's step function `H : G → G` that "sends `β` to
`β·α·γ^{F(β)}`". On the source's subgroup `G ≤ Z_p^*` (the mathlib subgroup `K` of an ambient
commutative group) with the generator containment `γ ∈ G`, the element `α ∈ G`, and the source's
`F : G → Fin q` for the codomain `{0, …, q − 1}`, it is the concrete endofunction
`β ↦ β * α * γ^{F β}`; it is the `H` consumed by the §11.2.5 analysis (its orbit is
`DiscreteLog.betaSequence H α` of Definition 11.5.2). This is the source-facing owner of `H`; the
reusable primitive is the foundation owner `DiscreteLog.stepFunction` of
`Ch11.Definition_11_5_1_StepFunction`, of which `source_step` is a definitional specialization. -/
noncomputable def source_step {G : Type u} [CommGroup G] (K : Subgroup G) {γ : G} (hγ : γ ∈ K)
    {q : ℕ} (α : K) (F : K → Fin q) : K → K :=
  DiscreteLog.stepFunction K hγ α F

/-- Normal-form companion bridging the source-facing `source_step` to the foundation owner:
`source_step K hγ α F` is `stepFunction K hγ α F`, so the two names for `H` agree definitionally. -/
theorem source_step_eq_stepFunction {G : Type u} [CommGroup G] (K : Subgroup G) {γ : G} (hγ : γ ∈ K)
    {q : ℕ} (α : K) (F : K → Fin q) :
    source_step K hγ α F = DiscreteLog.stepFunction K hγ α F :=
  sorry

/-- The defining equation of the source's step function, in the source's own notation: `H` sends
`β` to `β * α * γ^{F β}` on the source's subgroup `G`. -/
theorem source_step_apply {G : Type u} [CommGroup G] (K : Subgroup G) {γ : G} (hγ : γ ∈ K)
    {q : ℕ} (α : K) (F : K → Fin q) (β : K) :
    source_step K hγ α F β = β * α * ⟨γ ^ (F β).val, Subgroup.pow_mem K hγ _⟩ :=
  sorry

/-- The source's equation `β ↦ β·α·γ^{F(β)}` recovered in the ambient group: the value of `H` at
`β`, coerced into `G`, is `(β : G) * (α : G) * γ ^ (F β).val`. -/
theorem source_step_coe {G : Type u} [CommGroup G] (K : Subgroup G) {γ : G} (hγ : γ ∈ K)
    {q : ℕ} (α : K) (F : K → Fin q) (β : K) :
    (source_step K hγ α F β : G) = (β : G) * (α : G) * γ ^ (F β).val :=
  sorry

/-- Companion setup bundle for Definition 11.5.1: for a prime `p`, a prime `q` dividing `p − 1`,
and `γ : (ZMod p)ˣ` generating a subgroup of order `q` (recorded as `orderOf γ = q`), the source's
group `G := Subgroup.zpowers γ ≤ Z_p^*` carries the step function `H = source_step` for any `α ∈ G`
and `F : G → Fin q`. This exposes the §11.2.5 setup conditions at the concrete `Z_p^*` site; the
order identity `Nat.card (Subgroup.zpowers γ) = orderOf γ` is mathlib's `Nat.card_zpowers`. -/
theorem stepFunction_setup (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hq : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    orderOf γ = q ∧
      (∀ β : Subgroup.zpowers γ,
        (source_step (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F β : (ZMod p)ˣ) =
          (β : (ZMod p)ˣ) * (α : (ZMod p)ˣ) * γ ^ (F β).val) :=
  sorry

end DiscreteLog

end

/- Source object anchors for Definition 11.5.1: the generated subgroup, its order owner, the
membership and coercion API of the subgroup carrier, and the concrete `Z_p^*` cyclicity witness. -/
#check @DiscreteLog.stepFunction
#check @DiscreteLog.stepFunction_apply
#check @DiscreteLog.stepFunction_coe
#check @DiscreteLog.stepFunction_mem
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers_iff
#check @Subgroup.mem_zpowers
#check @Subgroup.coe_mul
#check @Subgroup.coe_pow
#check @Subgroup.pow_mem
#check @orderOf
#check @Nat.card_zpowers
#check @ZMod.isCyclic_units_prime
