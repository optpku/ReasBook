/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Defs

/-!
# Proposition 13.1.1: every module over the trivial ring is trivial

An `R`-module `M` may be zero. If `R` is the trivial ring, every `R`-module `M` is trivial:
for every `α : M`, `α = (1 : R) • α = (0 : R) • α = 0`.

The hypothesis `[Subsingleton R]` records that `R` is the trivial ring; over a ring this is
equivalent to `(0 : R) = 1`, which mathlib supplies as `Subsingleton.elim`.
-/

/-- Proposition 13.1.1: if `R` is the trivial ring, then every `R`-module `M` is trivial, i.e.
every `α : M` equals `0`. -/
public theorem eq_zero_of_subsingleton_ring {R : Type u} {M : Type v} [CommRing R] [Subsingleton R]
    [AddCommGroup M] [Module R M] (α : M) : α = 0 := by
  calc
    α = (1 : R) • α := (one_smul R α).symm
    _ = (0 : R) • α := congrArg (fun r : R => r • α) (Subsingleton.elim 1 0)
    _ = 0 := zero_smul R α

/-- Structural form of the trivial-module consequence: if `R` is the trivial ring, then the
carrier of every `R`-module `M` is a subsingleton. -/
public theorem subsingleton_of_subsingleton_ring {R : Type u} {M : Type v} [CommRing R]
    [Subsingleton R] [AddCommGroup M] [Module R M] : Subsingleton M := by
  apply subsingleton_of_forall_eq 0
  intro α
  exact eq_zero_of_subsingleton_ring (R := R) α
