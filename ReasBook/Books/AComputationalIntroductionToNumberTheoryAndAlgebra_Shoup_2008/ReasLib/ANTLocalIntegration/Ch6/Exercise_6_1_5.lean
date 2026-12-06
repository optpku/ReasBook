/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Exercise 6.1.5: finite cancellative commutative magmas are abelian groups

Shoup, Exercise 6.5: let `⋆` be a binary operation on a non-empty, finite set `G`. Assume `⋆` is
associative, commutative, and left cancellative (`a ⋆ b = a ⋆ c` implies `b = c`). Then `G`
under `⋆` forms an abelian group. In Lean the "set `G`" is the ambient carrier type `G`, `⋆` is
the explicit binary operation `op`, and "abelian group" is the canonical owner `CommGroup G`.

The main entry states the conclusion informally, as existence of an identity and of an inverse
operation: no monoid structure is assumed on `G`. The companion entry re-expresses the same
mathematics as existence of a `CommGroup G` whose multiplication is `op`.
-/

namespace Ch6

public section

/-- Exercise 6.1.5 (source Exercise 6.5): a nonempty finite type `G` equipped with an associative,
commutative, left-cancellative binary operation `op` admits an identity element `e` and an
inverse operation `inv` making `G` an abelian group: `op a e = op e a = a`, `op a (inv a) =
op (inv a) a = e` for all `a`, and `op` is commutative (associative by hypothesis). -/
theorem shoup_exercise_6_1_5 {G : Type} [Nonempty G] [Finite G] (op : G → G → G)
    (hassoc : ∀ a b c : G, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b : G, op a b = op b a)
    (hcancel : ∀ a b c : G, op a b = op a c → b = c) :
    ∃ (e : G) (inv : G → G),
      (∀ a : G, op a e = a) ∧ (∀ a : G, op e a = a) ∧
      (∀ a : G, op a (inv a) = e) ∧ (∀ a : G, op (inv a) a = e) ∧
      (∀ a b : G, op a b = op b a) :=
  sorry

/-- Exercise 6.1.5: canonical-layer companion of `Ch6.shoup_exercise_6_1_5`. A nonempty finite
type `G` with an associative, commutative, left-cancellative binary operation `op` carries a
`CommGroup` structure whose multiplication is `op`. -/
theorem exists_commGroup_of_finite_cancel {G : Type} [Nonempty G] [Finite G]
    (op : G → G → G)
    (hassoc : ∀ a b c : G, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b : G, op a b = op b a)
    (hcancel : ∀ a b c : G, op a b = op a c → b = c) :
    ∃ inst : CommGroup G, ∀ a b : G, @Mul.mul G inst.toMul a b = op a b :=
  sorry

/-! Exercise 6.1.5: canonical mathlib owners reused for the conclusion: `CommGroup`, the finite
cancellative monoid group surgeries, and the left-cancellation interface. -/

#check @CommGroup
#check @LeftCancelMonoid.groupOfFinite
#check @RightCancelMonoid.groupOfFinite
#check @CommMagma.IsLeftCancelMul.toIsCancelMul
#check @isLeftCancelMul_iff

end

end Ch6
