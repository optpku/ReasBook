/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily

/-!
# ε-almost strongly universal hash families

The reusable counted predicate behind Exercise 8.54. For a family `Φ : R → S → T` of hash
functions indexed by a finite key set `R` with values in a finite target `T`, and keys `H` uniform
over `R`, the source calls the family *ε-almost strongly universal* when every marginal `Φ_H(s)`
is uniform on `T` and every joint probability satisfies `P[Φ_H(s) = t ∩ Φ_H(s') = t'] ≤ ε / m`
with `m := |T|`, for distinct inputs `s ≠ s'` and all value pairs `(t, t')`.

The joint count `#(pairFiber Φ s s' t t') / |R|` is cleared of division as the law
`|T| * #(pairFiber Φ s s' t t') ≤ ε * |R|`, matching the division-free style of
`HashFamily.IsAlmostUniversal`. The uniform-marginal clause is kept as a separate component
`IsUniformMarginal` so that the pure counting law does not silently absorb a source assumption.
-/

public section

universe u v w x

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}

/-- Uniform marginals for the uniform key `H` over the finite set `R`: every value `Φ_H(s)` is
uniform on `T`, stated without division as the counting law `|T| * #(fiber of t) = |R|`. -/
def IsUniformMarginal (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T] : Prop :=
  ∀ s : S, ∀ t : T, Fintype.card T * ((Finset.univ : Finset R).filter (fun r ↦ Φ r s = t)).card =
      Fintype.card R

/-- A hash family `Φ : R → S → T` is ε-almost strongly universal when its marginals under a uniform
key are uniform on `T` and every joint count obeys `|T| * #(pairFiber Φ s s' t t') ≤ ε * |R|`,
the division-free form of `P[Φ_H(s) = t ∩ Φ_H(s') = t'] ≤ ε / |T|` for distinct inputs. -/
def IsAlmostStronglyUniversal (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T]
    (ε : ℚ) : Prop :=
  IsUniformMarginal Φ ∧
    ∀ s s' : S, s ≠ s' → ∀ t t' : T,
      (Fintype.card T : ℚ) * ((pairFiber Φ s s' t t').card : ℚ) ≤ ε * (Fintype.card R : ℚ)

/-- Specification of `IsAlmostStronglyUniversal`: the source definition as the uniform-marginal
clause together with the cleared joint-count bound. -/
theorem isAlmostStronglyUniversal_iff (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T]
    (ε : ℚ) :
    IsAlmostStronglyUniversal Φ ε ↔
      IsUniformMarginal Φ ∧
        ∀ s s' : S, s ≠ s' → ∀ t t' : T,
          (Fintype.card T : ℚ) * ((pairFiber Φ s s' t t').card : ℚ) ≤ ε * (Fintype.card R : ℚ) :=
  sorry

/-- The uniform-marginal clause of ε-almost strong universality. -/
theorem isAlmostStronglyUniversal_uniform {Φ : R → S → T} [Fintype R] [Fintype T]
    [DecidableEq T] {ε : ℚ} (h : IsAlmostStronglyUniversal Φ ε) : IsUniformMarginal Φ :=
  sorry

/-- The source joint bound of ε-almost strong universality, exposed on its own. -/
theorem isAlmostStronglyUniversal_pairFiber_le {Φ : R → S → T} [Fintype R] [Fintype T]
    [DecidableEq T] {ε : ℚ} (h : IsAlmostStronglyUniversal Φ ε) :
    ∀ s s' : S, s ≠ s' → ∀ t t' : T,
      (Fintype.card T : ℚ) * ((pairFiber Φ s s' t t').card : ℚ) ≤ ε * (Fintype.card R : ℚ) :=
  sorry

/-- Monotonicity of ε-almost strong universality in the parameter `ε`. -/
theorem IsAlmostStronglyUniversal.mono {Φ : R → S → T} [Fintype R] [Fintype T] [DecidableEq T]
    {ε ε' : ℚ} (h : IsAlmostStronglyUniversal Φ ε) (hε : ε ≤ ε') :
    IsAlmostStronglyUniversal Φ ε' :=
  sorry

/-- Double counting input-wise: the collision fiber of an input pair is the sum of the joint fibers
over all value pairs. -/
theorem card_collisionFiber_eq_sum_pairFiber (Φ : R → S → T) [Fintype R] [Fintype T]
    [DecidableEq T] (s s' : S) :
    (collisionFiber Φ s s').card = ∑ t : T, ∑ t' : T, (pairFiber Φ s s' t t').card :=
  sorry

end HashFamily

end
