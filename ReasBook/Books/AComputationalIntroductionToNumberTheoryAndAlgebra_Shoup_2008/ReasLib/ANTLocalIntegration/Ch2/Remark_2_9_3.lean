/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_2

/-!
# Remark 2.9.3: the square roots of `β ^ 2` in `Z_p^*`

Source (Shoup, following Theorem 2.19, printed as Theorem 2.9.2): if `α = β ^ 2` for some
`β ∈ Z_p^*` with `p` an odd prime, then `α` has precisely two square roots in `Z_p^*`, namely
`β` and `-β`.

Translation dictionary: `Z_p^*` is the bundled unit group `(ZMod p)ˣ`, the square roots of a
unit `α` are the concrete finite set `ZMod.Units.sqRoots α = {γ : Rˣ | γ ^ 2 = α}`, and the
two roots are `β` and `-β`. The reusable fiber characterization compares the root set with the
pair `{β, -β}`, and the labeled entry `sqRoots_prime` states the source claim, with
`card_sqRoots_prime` recording "precisely two" by cardinality.
-/

public section

namespace ZMod.Units

/-- The square roots of a unit `α` in a commutative ring `R` with finitely many units: the
concrete finite set `{γ : Rˣ | γ ^ 2 = α}` obtained by filtering all units. -/
def sqRoots (R : Type u) [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ] (α : Rˣ) :
    Finset Rˣ :=
  Finset.univ.filter (fun γ : Rˣ ↦ γ ^ 2 = α)

/-- Membership in `sqRoots`: a unit `γ` is a square root of `α` exactly when `γ ^ 2 = α`. -/
theorem mem_sqRoots (R : Type u) [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]
    (γ α : Rˣ) : γ ∈ sqRoots R α ↔ γ ^ 2 = α :=
  sorry

/-- Over a commutative ring without zero divisors, the square roots of `β ^ 2` are exactly `β`
and `-β`. This is the fiber characterization underlying the source's first clause. -/
theorem sq_eq_iff_mem_sqRoots (R : Type u) [CommRing R] [NoZeroDivisors R]
    [Fintype Rˣ] [DecidableEq Rˣ] (γ β : Rˣ) :
    γ ∈ sqRoots R (β ^ 2) ↔ γ = β ∨ γ = -β :=
  sorry

/-- The root set of `α` is exactly the pair `{β, -β}` precisely when `α = β ^ 2`. -/
theorem sqRoots_eq_pair_iff (R : Type u) [CommRing R] [NoZeroDivisors R]
    [Fintype Rˣ] [DecidableEq Rˣ] (α β : Rˣ) :
    sqRoots R α = ({β, -β} : Finset Rˣ) ↔ α = β ^ 2 :=
  sorry

/-- Remark 2.9.3: if `p` is an odd prime and `α = β ^ 2` for some `β ∈ Z_p^*`, then the square
roots of `α` in `Z_p^*` are exactly `β` and `-β`, i.e. `sqRoots α = {β, -β}`. -/
theorem sqRoots_prime (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (β : (ZMod p)ˣ)
    (α : (ZMod p)ˣ) (hα : α = β ^ 2) :
    sqRoots (ZMod p) α = ({β, -β} : Finset (ZMod p)ˣ) :=
  sorry

/-- For an odd prime `p` and `β ∈ Z_p^*`, the unit `α = β ^ 2` has precisely two square roots
in `Z_p^*`: `(sqRoots α).card = 2`. -/
theorem card_sqRoots_prime (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (β : (ZMod p)ˣ)
    (α : (ZMod p)ˣ) (hα : α = β ^ 2) :
    (sqRoots (ZMod p) α).card = 2 :=
  sorry

end ZMod.Units

end
