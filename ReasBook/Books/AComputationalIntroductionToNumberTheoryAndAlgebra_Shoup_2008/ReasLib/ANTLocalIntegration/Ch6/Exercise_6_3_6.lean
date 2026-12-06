/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure

/-!
# Exercise 6.3.6: a congruence compatible with addition is the congruence modulo its kernel

Shoup, Exercise 6.20 (labelled Exercise 6.3.6 here), §6.3 *Cosets and quotient groups*. Let `G` be
an abelian group written additively, and let `∼` be an equivalence relation on `G` that is
*compatible with addition on the left*: for all `a, a', b ∈ G`, if `a ∼ a'` then `a + b ∼ a' + b`.

The item has two independent source clauses:

* the *kernel* `H := {a ∈ G : a ∼ 0}` of `∼` is a subgroup of `G` (the source sets
  `0_G := 0`), and
* for all `a, b ∈ G`, `a ∼ b` if and only if `a ≡ b (mod H)`, i.e. `a - b ∈ H`.

The compatibility hypothesis is formalized by `Ch6.IsAddCompatible`; together with the equivalence
relation hypotheses it yields the canonical mathlib owner `AddCon G` of additive congruences via
`Ch6.addConOfEquiv`. The kernel `H` is the concrete additive subgroup `Ch6.addConKernel c` with
carrier `{a : G | c.toSetoid a 0}`. The quotient relation `a ≡ b (mod H)` is mathlib's coset
relation `QuotientAddGroup.leftRel H` (additive form of Notation 6.3.2), whose membership is
`-a + b ∈ H`, i.e. `a - b ∈ H` in a commutative group. The main labelled entries are the two atomic
declarations `exercise_6_3_6_kernel` and `exercise_6_3_6_iff`, with companions exposing the kernel
and the construction of the congruence from the raw source data.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.3.6 (setup): additive compatibility of the relation `r` on the additive group `G`.
The source hypothesis "for all `a, a', b ∈ G`, if `a ∼ a'` then `a + b ∼ a' + b`" is recorded as
`r (a + b) (a' + b)` for all such `a, a', b`; this is the non-symmetric (left-)translation form
that the source actually uses, so `r` is not assumed symmetric. -/
def IsAddCompatible {G : Type u} [Add G] (r : G → G → Prop) : Prop :=
  ∀ ⦃a a' b : G⦄, r a a' → r (a + b) (a' + b)

/-- Defining property of additive compatibility: `IsAddCompatible r` holds exactly when every
`a ∼ a'` implies `a + b ∼ a' + b`. -/
theorem isAddCompatible_iff {G : Type u} [Add G] {r : G → G → Prop} :
    IsAddCompatible r ↔ ∀ ⦃a a' b : G⦄, r a a' → r (a + b) (a' + b) :=
  sorry

/-- The source's translation-compatibility hypothesis
`r a a' → r (a + b) (a' + b)` together with transitivity gives the two-sided additive
congruence law `r w x → r y z → r (w + y) (x + z)`. -/
theorem addCompatible_add {G : Type u} [AddCommMonoid G] {r : G → G → Prop} (hr_trans : IsTrans G r)
    (hr : IsAddCompatible r) {w x y z : G} (hwx : r w x) (hyz : r y z) : r (w + y) (x + z) :=
  sorry

/-- Construction of the canonical congruence from the raw source data: an equivalence relation `r`
on `G` which is compatible with addition (in the left-translation sense of
`Ch6.IsAddCompatible`) is the underlying relation of an additive congruence `AddCon G`. The
non-Prop content is exactly the relation `r`; only the `AddCon` proof fields are deferred. -/
def addConOfEquiv {G : Type u} [AddCommGroup G] (r : G → G → Prop) (hr_refl : Std.Refl r)
    (hr_symm : Std.Symm r) (hr_trans : IsTrans G r) (hr : IsAddCompatible r) : AddCon G :=
  { toSetoid :=
      { r := r
        iseqv :=
          ⟨fun x ↦ hr_refl.refl x, fun h ↦ hr_symm.symm _ _ h,
            fun h₁ h₂ ↦ hr_trans.trans _ _ _ h₁ h₂⟩ }
    add' := fun hwx hyz ↦ addCompatible_add hr_trans hr hwx hyz }

/-- Spec of `addConOfEquiv`: its underlying relation is the original relation `r`. -/
theorem addConOfEquiv_apply_iff {G : Type u} [AddCommGroup G] (r : G → G → Prop) (hr_refl : Std.Refl r)
    (hr_symm : Std.Symm r) (hr_trans : IsTrans G r) (hr : IsAddCompatible r) (a b : G) :
    (addConOfEquiv r hr_refl hr_symm hr_trans hr).toSetoid a b ↔ r a b :=
  sorry

/-- The kernel of an additive congruence: the source's `H := {a ∈ G : a ∼ 0_G}` as the concrete
`AddSubgroup G` with carrier `{a : G | c.toSetoid a 0}`. The non-Prop content is exactly that
carrier; the subgroup closure proofs are the deferred `AddSubgroup.mk` fields. -/
def addConKernel {G : Type u} [AddGroup G] (c : AddCon G) : AddSubgroup G :=
  AddSubgroup.mk
    { carrier := {a : G | c.toSetoid a 0}
      add_mem' := fun _ _ ↦ sorry
      zero_mem' := sorry }
    (fun _ ↦ sorry)

/-- Carrier spec of `addConKernel`: the kernel subgroup is the set of elements congruent to `0`. -/
theorem coe_addConKernel {G : Type u} [AddGroup G] (c : AddCon G) :
    (addConKernel c : Set G) = {a : G | c.toSetoid a 0} :=
  sorry

/-- Membership API for `addConKernel`: `a ∈ H ↔ a ∼ 0_G`. -/
theorem mem_addConKernel_iff {G : Type u} [AddGroup G] (c : AddCon G) (a : G) :
    a ∈ addConKernel c ↔ c.toSetoid a 0 :=
  sorry

/-- The kernel of a congruence is a subgroup of `G` in the sense of the project's closure owner
`Ch6.IsAddSubgroupClosure`; the concrete witness is `Ch6.addConKernel c`. -/
theorem addConKernel_isAddSubgroupClosure {G : Type u} [AddGroup G] (c : AddCon G) :
    IsAddSubgroupClosure {a : G | c.toSetoid a 0} :=
  sorry

/-- A congruence agrees with the coset relation modulo its own kernel: `c.toSetoid a b` if and only
if `-a + b ∈ addConKernel c`. This is the canonical form of the source's second clause, valid for
any additive group. -/
theorem kernel_iff_leftRel {G : Type u} [AddGroup G] (c : AddCon G) (a b : G) :
    c.toSetoid a b ↔ QuotientAddGroup.leftRel (addConKernel c) a b :=
  sorry

/-- Exercise 6.3.6 (1): if `G` is an abelian additive group and `r` is an equivalence relation on
`G` compatible with addition (for all `a, a', b`, `r a a' → r (a + b) (a' + b)`), then the kernel
`H := {a ∈ G : r a 0}` is an additive subgroup of `G`. This is the source's first clause, stated
through `Ch6.IsAddSubgroupClosure`; the concrete witness is `addConKernel (addConOfEquiv …)`,
whose carrier is `{a : G | r a 0}`. -/
theorem exercise_6_3_6_kernel {G : Type u} [AddCommGroup G] (r : G → G → Prop)
    (hr_refl : Std.Refl r) (hr_symm : Std.Symm r) (hr_trans : IsTrans G r)
    (hr : IsAddCompatible r) :
    IsAddSubgroupClosure {a : G | r a 0} :=
  sorry

/-- Exercise 6.3.6 (2): under the same hypotheses, for all `a, b ∈ G` the congruence `a ∼ b` holds
if and only if `a ≡ b (mod H)` for the kernel `H := {a : G | r a 0}`, i.e. `a - b ∈ H`, where
`H` is the subgroup `addConKernel (addConOfEquiv r hr_refl hr_symm hr_trans hr)` whose carrier is
`{a : G | r a 0}` (canonically, `QuotientAddGroup.leftRel H a b` is `-a + b ∈ H`). This is the
source's second clause, split into an atomic declaration. -/
theorem exercise_6_3_6_iff {G : Type u} [AddCommGroup G] (r : G → G → Prop)
    (hr_refl : Std.Refl r) (hr_symm : Std.Symm r) (hr_trans : IsTrans G r)
    (hr : IsAddCompatible r) (a b : G) :
    r a b ↔ a - b ∈ addConKernel (addConOfEquiv r hr_refl hr_symm hr_trans hr) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.3.6: the kernel carrier constructor
-- `AddSubgroup.mk`, and the source's congruence `a ≡ b (mod H)` as mathlib's additive coset
-- relation `QuotientAddGroup.leftRel`.
#check @AddSubgroup.mk
#check @QuotientAddGroup.leftRel
#check @QuotientAddGroup.leftRel_apply
#check @QuotientAddGroup.eq
#check @AddSubgroup.toSubgroup
