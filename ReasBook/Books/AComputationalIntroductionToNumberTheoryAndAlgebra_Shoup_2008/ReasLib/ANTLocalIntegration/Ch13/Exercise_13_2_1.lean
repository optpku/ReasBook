/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Submodules of a submodule (Exercise 13.2.1)

For a submodule `N` of an `R`-module `M`, a set `P ⊆ N` is a submodule of `M` exactly when
it is a submodule of the subtype `N`.  The two directions are given by pushing forward along
the inclusion `N → M` (`Submodule.map`) and pulling back along it (`Submodule.comap`).
-/

public section

open Submodule

universe u v

namespace Submodule

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Exercise 13.2.1: for `P ⊆ N ⊆ M`, the set `P` is a submodule of `M` if and only if
`{x : N | (x : M) ∈ P}` is a submodule of the submodule `N`. -/
theorem submodule_iff_subtype {N : Submodule R M} {P : Set M} (hPN : P ⊆ (N : Set M)) :
    (∃ S : Submodule R M, (S : Set M) = P) ↔
      ∃ S : Submodule R N, (S : Set N) = {x : N | (x : M) ∈ P} :=
  sorry

/-- Exercise 13.2.1 (1): a submodule of `M` contained in `N` restricts to a submodule of `N`. -/
theorem submodule_of_submodule_of_subtype {N : Submodule R M} {P : Set M}
    (hPN : P ⊆ (N : Set M)) (hP : ∃ S : Submodule R M, (S : Set M) = P) :
    ∃ S : Submodule R N, (S : Set N) = {x : N | (x : M) ∈ P} :=
  sorry

/-- Exercise 13.2.1 (2): a submodule of `N` pushes forward along the inclusion `N → M` to a
submodule of `M`. -/
theorem submodule_of_submodule_of_subtype' {N : Submodule R M} {P : Set M}
    (hPN : P ⊆ (N : Set M))
    (hP : ∃ S : Submodule R N, (S : Set N) = {x : N | (x : M) ∈ P}) :
    ∃ S : Submodule R M, (S : Set M) = P :=
  sorry

end Submodule
