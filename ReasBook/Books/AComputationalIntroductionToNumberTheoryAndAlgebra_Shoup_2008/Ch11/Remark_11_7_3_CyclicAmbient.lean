/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# The generic ambient hypothesis for the discrete-log algorithms of Chapter 11

Source (Shoup, §11.4 Notes, Remark 11.7.3): every algorithm presented in Chapter 11 is
completely "generic"; it works in any finite cyclic group, and the only property of
`Z_p^* = (ZMod p)ˣ` that is used is that it is a cyclic group.

This module owns the reusable primitive for that remark: the `Prop`-valued class
`DiscreteLog.IsCyclicAmbient G`, which names the remark's standing hypothesis on the ambient
group `G` in the source's own terms (finite and cyclic), together with its companion instance and
its closure under subgroups. It stores no data — both defining conditions are `Prop`-valued facts
about the fixed carrier `G` — so the carrier `G`, the generator `γ`, and a subgroup `H` remain
explicit parameters at each use site. Later Chapter 11 algorithmic items
(`Ch11.Exercise_11_4_2`, `Ch11.Proposition_11_5_1`) and the Chapter 15 non-generic item can take
`[IsCyclicAmbient G]` as an ambient hypothesis instead of hardcoding `(ZMod p)ˣ`.

Statements only; the sole deferred proof obligation is the `Prop`-valued class companion lemma.
-/

@[expose] public section

namespace DiscreteLog

/-- The source's generic ambient hypothesis: the group `G` is finite and cyclic. This is exactly
the only property of `Z_p^*` that the Chapter 11 discrete-log algorithms exploit. It is
`Prop`-valued and stores no data; `G` stays a fixed explicit carrier. -/
class IsCyclicAmbient (G : Type u) [Group G] : Prop where
  /-- The ambient group is finite. -/
  finite : Finite G
  /-- The ambient group is cyclic. -/
  cyclic : IsCyclic G

/-- Source-companion bundle for the generic ambient hypothesis: `IsCyclicAmbient G` holds exactly
when the group `G` is finite and cyclic. This exposes the class's two defining conditions together
for downstream use. -/
theorem IsCyclicAmbient.spec (G : Type u) [Group G] :
    IsCyclicAmbient G ↔ (Finite G ∧ IsCyclic G) :=
  sorry

/-- The canonical companion instance for the ambient hypothesis: any finite cyclic group is a
finite cyclic ambient group. This is the class floor that makes `[IsCyclicAmbient G]` recoverable
from the standard `[Finite G] [IsCyclic G]` facts by instance search. -/
instance instIsCyclicAmbientOfIsCyclic (G : Type u) [Group G] [Finite G] [IsCyclic G] :
    IsCyclicAmbient G where
  finite := ‹Finite G›
  cyclic := ‹IsCyclic G›

/-- The generic ambient hypothesis supplies finiteness of the ambient group as an instance. -/
instance IsCyclicAmbient.toFinite (G : Type u) [Group G] [IsCyclicAmbient G] : Finite G :=
  IsCyclicAmbient.finite

/-- The generic ambient hypothesis supplies cyclicity of the ambient group as an instance. -/
instance IsCyclicAmbient.toIsCyclic (G : Type u) [Group G] [IsCyclicAmbient G] : IsCyclic G :=
  IsCyclicAmbient.cyclic

/-- The generic ambient hypothesis is inherited by subgroups: a subgroup `H` of a finite cyclic
ambient group is itself a finite cyclic ambient group. This supports the chapter's subgroup layer
(the carrier `↥(Subgroup.zpowers γ)` of order `q`). -/
instance subgroup_isCyclicAmbient (G : Type u) [Group G] [IsCyclicAmbient G] (H : Subgroup G) :
    IsCyclicAmbient H where
  finite := inferInstance
  cyclic := Subgroup.isCyclic H

/-- Presentation bridge between the two generator forms used across the chapter: under the generic
ambient hypothesis, a generator `γ` (a `γ` whose generated subgroup is everything) has order equal
to the cardinality of `G`. -/
theorem IsCyclicAmbient.orderOf_eq_card_of_zpowers_eq_top (G : Type u) [Group G]
    [IsCyclicAmbient G] {γ : G} (hγ : Subgroup.zpowers γ = ⊤) :
    orderOf γ = Nat.card G :=
  sorry

end DiscreteLog
