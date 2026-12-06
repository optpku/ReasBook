/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Definition 6.4.1: group homomorphisms of abelian groups

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 160.



Translation. An element `ρ : G →+ G'` of `AddMonoidHom` is precisely such a function, bundled
together with its additive law `AddMonoidHom.map_add'`. The left-hand addition is in `G`
(`a + b : G`) and the right-hand addition is in `G'` (`ρ a + ρ b : G'`).
-/

universe u v

variable (G : Type u) (G' : Type v) [AddCommGroup G] [AddCommGroup G']

/- Definition 6.4.1 (1): a group homomorphism of the abelian groups `G` and `G'` is
precisely an element `ρ : G →+ G'` of `AddMonoidHom`.

Definition 6.4.1 (2): such a `ρ` satisfies `ρ (a + b) = ρ a + ρ b` for all `a b : G`, with
addition on the left in `G` and on the right in `G'`. -/
#check (AddMonoidHom G G' : Type (max u v))
#check (map_add : ∀ {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
  (ρ : G →+ G') (a b : G), ρ (a + b) = ρ a + ρ b)
