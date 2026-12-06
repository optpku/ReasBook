/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Remark 6.4.1: the two additions in the homomorphism law
-/

public section

universe u v

/- Remark 6.4.1: in the equality `ρ (a + b) = ρ a + ρ b` of Definition 6.4.1, the addition on
the left-hand side takes place in `G`, while the addition on the right-hand side takes place in
`G'`. Lean enforces this by the types `a + b : G` and `ρ a + ρ b : G'`; the law itself is the
canonical `AddHomClass.map_add` field, so the remark needs no new owner. -/
#check @AddHomClass.map_add
#check @AddMonoidHom.map_add'
#check (map_add : ∀ {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
  (ρ : G →+ G') (a b : G), ρ (a + b) = ρ a + ρ b)
