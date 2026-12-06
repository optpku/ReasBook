/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Group.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exercise 6.1.6: cancellation without finiteness does not give a group

Shoup, Exercise 6.6: Exercise 6.5 shows that a nonempty finite set with an associative,
commutative and cancellative binary operation forms an abelian group. This item shows that the
finiteness hypothesis is necessary: there is an infinite cancellative commutative monoid that is
not a group. The witness used here is the natural numbers `ℕ` under multiplication, which is
infinite, commutative and cancellative, but in which `2` has no multiplicative inverse.
-/

namespace Ch6

public section

/-- Exercise 6.1.6 (source Exercise 6.6): the finiteness hypothesis of Exercise 6.5 cannot be
dropped. There is an infinite set `G` with a binary operation `op : G → G → G` that is
associative, commutative, cancellative on the left (`op a b = op a c → b = c`) and has a
two-sided identity, yet `G` under `op` is not a group (no operation inverting every element
with respect to that identity exists): take `G = ℕ` with `op = (*)`. It is infinite and every
element is cancellable, but `2` has no multiplicative inverse in `ℕ`. Thus all hypotheses of
Exercise 6.5 except finiteness (and nonemptiness) hold while its conclusion fails. -/
theorem shoup_exercise_6_1_6 :
    ∃ (G : Type) (op : G → G → G) (e : G),
      (∀ a b c : G, op (op a b) c = op a (op b c)) ∧
      (∀ a b : G, op a b = op b a) ∧
      (∀ a b c : G, op a b = op a c → b = c) ∧
      (∀ a : G, op e a = a) ∧ (∀ a : G, op a e = a) ∧
      Infinite G ∧ ∃ a : G, ∀ b : G, op a b ≠ e :=
  sorry

end

end Ch6
