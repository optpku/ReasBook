/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Noetherian.Filter
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Order.Filter.EventuallyConst

/-!
# Theorem 16.17.6: ascending chains of ideals in a principal ideal domain stabilize

Source (Shoup, Theorem 16.17.6). If `D` is a PID and `I₁ ⊆ I₂ ⊆ ⋯` are ideals of `D`, then there
exists an integer `k` such that `I_k = I_{k+1} = ⋯`.

Translation. A PID is `[CommRing D] [IsDomain D] [IsPrincipalIdealRing D]`. The increasing chain
`I₁ ⊆ I₂ ⊆ ⋯` is a monotone order hom `I : ℕ →o Ideal D` (the project convention of Exercise
7.5.13, indexed from `0`). The source's ultimate equalities `I_k = I_{k+1} = ⋯` are recovered by
the stabilization statement `∃ k, ∀ j, k ≤ j → I k = I j`, which is the `atTop` view of
`Filter.EventuallyConst`. The mathematical content is Noetherianity of a principal ideal ring,
supplied by the mathlib instance `PrincipalIdealRing.isNoetherianRing`.
-/

public section

namespace IsPrincipalIdealRing

/-- Theorem 16.17.6: if `D` is a principal ideal domain and `I : ℕ →o Ideal D` is an increasing
chain of ideals of `D`, then there is an index `k` such that `I k = I j` for every `j ≥ k`. -/
theorem exists_stabilizes_of_monotone (D : Type u) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (I : ℕ →o Ideal D) :
    ∃ k : ℕ, ∀ j : ℕ, k ≤ j → I k = I j :=
  by
    obtain ⟨k, hk⟩ := Filter.eventuallyConst_atTop.mp (eventuallyConst_of_isNoetherian I)
    exact ⟨k, fun j hj => (hk j hj).symm⟩

/-- Theorem 16.17.6, equal-tail form: for an increasing chain of ideals in a principal ideal
domain there is `k` with `I k = I (k + 1)` and all later ideals equal to `I k`. -/
theorem exists_eq_succ_and_eq_tail_of_monotone (D : Type u) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (I : ℕ →o Ideal D) :
    ∃ k : ℕ, I k = I (k + 1) ∧ ∀ j : ℕ, k ≤ j → I k = I j :=
  by
    obtain ⟨k, hk⟩ := exists_stabilizes_of_monotone D I
    exact ⟨k, hk (k + 1) (Nat.le_succ k), hk⟩

section EventuallyConst

variable (D : Type u) [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]

omit [IsDomain D] in
/-- Theorem 16.17.6, filter form: an increasing chain of ideals in a principal ideal domain is
eventually constant at `atTop`. The domain assumption is not needed for this view, hence the
`omit`. -/
theorem eventuallyConst_of_monotone (I : ℕ →o Ideal D) :
    Filter.atTop.EventuallyConst I :=
  eventuallyConst_of_isNoetherian I

end EventuallyConst

/-- Strict generalization of the chain-stabilization statement: for a commutative ring `R` whose
ideals are all principal, every increasing chain of ideals stabilizes. The domain hypothesis of
the labeled statement is not used; this companion follows from Noetherianity alone. -/
theorem exists_stabilizes_of_isPrincipalIdealRing (R : Type u) [CommRing R]
    [IsPrincipalIdealRing R] (I : ℕ →o Ideal R) :
    ∃ k : ℕ, ∀ j : ℕ, k ≤ j → I k = I j :=
  by
    obtain ⟨k, hk⟩ := Filter.eventuallyConst_atTop.mp (eventuallyConst_of_isNoetherian I)
    exact ⟨k, fun j hj => (hk j hj).symm⟩

end IsPrincipalIdealRing

end

-- Theorem 16.17.6 (canonical reuse): the Noetherian chain theorem, the PID/PIR-to-Noetherian
-- instance, and the `atTop` unfolding of `EventuallyConst`.
#check @eventuallyConst_of_isNoetherian
#check @PrincipalIdealRing.isNoetherianRing
#check @Filter.eventuallyConst_atTop
