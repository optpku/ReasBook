/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Exercise 7.4.7: homogeneous parts `H_m` of the multi-variate polynomial ring

Shoup, §7.2.4 "Multi-variate polynomials", Exercise 7.21 (printed as Exercise 7.4.7): for a ring `R`
and `R[X₁, …, Xₙ]`, `H_m` is the subset of polynomials expressible as a finite `R`-linear
combination `a₁μ₁ + ⋯ + a_kμ_k` of monomials `μᵢ` of total degree `m` (`0 ∈ H_m`, and `H₀ = R`).
Polynomials lying in some `H_m` are called *homogeneous*.

Following the decision ladder, this item mostly *identifies* canonical owners:

* `H_m` is mathlib's `MvPolynomial.homogeneousSubmodule σ R m`, the submodule of `MvPolynomial σ R`
  supported on exponent vectors of total degree `m`; the source's "finite `R`-linear combination of
  degree-`m` monomials" reading is `MvPolynomial.homogeneousSubmodule_eq_finsupp_supported`, and
  membership `g ∈ H_m` is `MvPolynomial.IsHomogeneous g m` (`mem_homogeneousSubmodule`);
* `H₀ = R` is `MvPolynomial.homogeneousSubmodule_zero`, i.e. `H₀ = 1 = ⊥`'s constant submodule;
* `Deg` is `MvPolynomial.totalDegree`;
* clauses (a), (b), (d ≤) are `MvPolynomial.IsHomogeneous.add`, `MvPolynomial.IsHomogeneous.mul`
  and `MvPolynomial.totalDegree_mul`;
* clause (c) is the homogeneous decomposition `MvPolynomial.sum_homogeneousComponent` together with
  `MvPolynomial.homogeneousComponent_of_mem` (uniqueness);
* clause (d =) is `MvPolynomial.totalDegree_mul_of_isDomain`.

The one genuinely new source notion is the textbook adjective "homogeneous polynomial", carried by
the Prop-valued owner `Ch7.IsHomogeneousPolynomial`; the four "Show that" clauses are stated over
the shipped owners so the source's subset/`Deg` phrasing stays reachable. All theorem bodies are
`:= sorry`: this is the statement stage.
-/

public section

universe u v

open MvPolynomial Finset

namespace Ch7

variable {σ : Type u} {R : Type v}

/-- Exercise 7.4.7. A polynomial is *homogeneous* when it belongs to `H_m` for some `m`, i.e. it is
a finite `R`-linear combination of monomials of a single total degree `m`. This is the source-facing
owner of the textbook adjective, stated over the shipped predicate `MvPolynomial.IsHomogeneous`
(membership in `MvPolynomial.homogeneousSubmodule σ R m`). -/
def IsHomogeneousPolynomial [CommSemiring R] (φ : MvPolynomial σ R) : Prop :=
  ∃ m, φ.IsHomogeneous m

/-- Exercise 7.4.7. A nonzero homogeneous polynomial is homogeneous of its own total degree:
`φ` lies in some `H_m` and `φ ≠ 0` exactly when `φ ∈ H_m` for `m = Deg φ`. -/
theorem IsHomogeneousPolynomial_iff [CommSemiring R] {φ : MvPolynomial σ R} (hφ : φ ≠ 0) :
    IsHomogeneousPolynomial φ ↔ φ.IsHomogeneous φ.totalDegree :=
  sorry

/-- A polynomial is homogeneous exactly when it vanishes or is homogeneous of its total degree:
`φ` lies in some `H_m` iff `φ = 0` or `φ ∈ H_{Deg φ}`. -/
theorem IsHomogeneousPolynomial.isHomogeneous [CommSemiring R] {φ : MvPolynomial σ R} :
    IsHomogeneousPolynomial φ ↔ φ = 0 ∨ φ.IsHomogeneous φ.totalDegree :=
  sorry

/-- Exercise 7.4.7. Homogeneity is closed under addition: the sum of two homogeneous polynomials is
homogeneous. This is the source-level predicate reading of clause (a). -/
theorem IsHomogeneousPolynomial.add [CommSemiring R] {φ ψ : MvPolynomial σ R}
    {m : ℕ} (hφ : φ.IsHomogeneous m) (hψ : ψ.IsHomogeneous m) :
    IsHomogeneousPolynomial (φ + ψ) :=
  sorry

/-- Exercise 7.4.7. Homogeneity is closed under multiplication: the product of two homogeneous
polynomials is homogeneous. This is the source-level predicate reading of clause (b). -/
theorem IsHomogeneousPolynomial.mul [CommSemiring R] {φ ψ : MvPolynomial σ R}
    (hφ : IsHomogeneousPolynomial φ) (hψ : IsHomogeneousPolynomial ψ) :
    IsHomogeneousPolynomial (φ * ψ) :=
  sorry

/-- Exercise 7.4.7 (1). If `g, h ∈ H_m`, then `g + h ∈ H_m`: the subset `H_m` is closed under
addition. Here `H_m` is `MvPolynomial.homogeneousSubmodule σ R m` (the source's finite `R`-linear
combinations of total-degree-`m` monomials); this reuses `MvPolynomial.IsHomogeneous.add` /
`Submodule.add_mem`. -/
theorem exercise_7_4_7_add [CommRing R] {m : ℕ} {g h : MvPolynomial σ R}
    (hg : g ∈ homogeneousSubmodule σ R m) (hh : h ∈ homogeneousSubmodule σ R m) :
    g + h ∈ homogeneousSubmodule σ R m :=
  sorry

/-- Exercise 7.4.7 (2). If `g ∈ H_ℓ` and `h ∈ H_m`, then `g * h ∈ H_{ℓ + m}`: the product of a
degree-`ℓ` homogeneous polynomial and a degree-`m` homogeneous polynomial has total degree `ℓ + m`.
This reuses `MvPolynomial.IsHomogeneous.mul` / `MvPolynomial.homogeneousSubmodule_mul`. -/
theorem exercise_7_4_7_mul [CommRing R] {ℓ m : ℕ} {g h : MvPolynomial σ R}
    (hg : g ∈ homogeneousSubmodule σ R ℓ) (hh : h ∈ homogeneousSubmodule σ R m) :
    g * h ∈ homogeneousSubmodule σ R (ℓ + m) :=
  sorry

/-- Exercise 7.4.7 (3). Every polynomial `g` decomposes as the sum of its homogeneous parts
`g_0 + ⋯ + g_d` with `g_i ∈ H_i`, truncated at the source's `d = Deg(g)`; here the parts are the
canonical projections `MvPolynomial.homogeneousComponent i g`. This is the existence half of
clause (c), reusing `MvPolynomial.sum_homogeneousComponent`. -/
theorem exercise_7_4_7_totalDegree_decomposition [CommRing R] (g : MvPolynomial σ R) :
    (∑ i ∈ range (g.totalDegree + 1), homogeneousComponent i g) = g :=
  sorry

/-- Exercise 7.4.7 (3). In the source decomposition `g = g_0 + ⋯ + g_d` with `d = Deg(g)`, the top
part `g_d` is nonzero for a nonzero `g`. Here `d = g.totalDegree` and `g_d` is the canonical
projection `MvPolynomial.homogeneousComponent g.totalDegree g`. -/
theorem exercise_7_4_7_top_component_ne_zero [CommRing R] {g : MvPolynomial σ R} (hg : g ≠ 0) :
    homogeneousComponent g.totalDegree g ≠ 0 :=
  sorry

/-- Exercise 7.4.7 (3). The homogeneous decomposition is unique on the source range `0, …, d` with
`d = Deg g`: any expression `g = ∑_{i ≤ Deg(g)} f_i` with `f_i ∈ H_i` must have `f_i = g_i` for
every `i ∈ range (g.totalDegree + 1)`, where `g_i` is the canonical
`MvPolynomial.homogeneousComponent i g`. This is the uniqueness half of clause (c), reusing
`MvPolynomial.homogeneousComponent_of_mem`. -/
theorem exercise_7_4_7_decomposition_unique [CommRing R] {g : MvPolynomial σ R}
    {f : ℕ → MvPolynomial σ R} (hmem : ∀ i, f i ∈ homogeneousSubmodule σ R i)
    (hsum : (∑ i ∈ range (g.totalDegree + 1), f i) = g) :
    ∀ i ∈ range (g.totalDegree + 1), f i = homogeneousComponent i g :=
  sorry

/-- Exercise 7.4.7 (4). For all polynomials `g, h`, `Deg (g * h) ≤ Deg g + Deg h`; here `Deg` is
`MvPolynomial.totalDegree`. This is the inequality half of clause (d), reusing
`MvPolynomial.totalDegree_mul`. -/
theorem exercise_7_4_7_totalDegree_mul_le [CommRing R] (g h : MvPolynomial σ R) :
    (g * h).totalDegree ≤ g.totalDegree + h.totalDegree :=
  sorry

/-- Exercise 7.4.7 (4). If `R` is an integral domain and `g, h` are nonzero, then
`Deg (g * h) = Deg g + Deg h`; here `Deg` is `MvPolynomial.totalDegree`. This is the equality half
of clause (d), reusing `MvPolynomial.totalDegree_mul_of_isDomain`. The nonzero hypotheses make the
claim correct under the convention `totalDegree 0 = 0`: the argument would fail for a zero product
with `Deg 1 = 0`. They match the canonical API. -/
theorem exercise_7_4_7_totalDegree_mul_eq [CommRing R] [IsDomain R] {g h : MvPolynomial σ R}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).totalDegree = g.totalDegree + h.totalDegree :=
  sorry

end Ch7

end

/- Main labeled entry for this item: Shoup Exercise 7.21 (printed as Exercise 7.4.7) on the
homogeneous parts `H_m` of `R[X₁, …, Xₙ]`. The source subset `H_m`, its membership, and the
homogeneous decomposition are mathlib's `MvPolynomial.homogeneousSubmodule σ R m`,
`MvPolynomial.IsHomogeneous`, and `MvPolynomial.homogeneousComponent`; the four "Show that" clauses
are `Ch7.exercise_7_4_7_add` (a), `Ch7.exercise_7_4_7_mul` (b), the three `(3)`-suffixed
decomposition facts (c), and `Ch7.exercise_7_4_7_totalDegree_mul_le` / `_eq` (d). The new
source-facing adjective owner is `Ch7.IsHomogeneousPolynomial` with `_iff` (a nonzero homogeneous
polynomial is homogeneous of its own `totalDegree`), `.isHomogeneous` (`φ` is homogeneous iff
`φ = 0` or `φ ∈ H_{Deg φ}`), and closure companions.
Below are the reused canonical owners. -/
#check @MvPolynomial.homogeneousSubmodule
#check @MvPolynomial.mem_homogeneousSubmodule
#check @MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
#check @MvPolynomial.homogeneousSubmodule_zero
#check @MvPolynomial.IsHomogeneous
#check @MvPolynomial.IsHomogeneous.add
#check @MvPolynomial.IsHomogeneous.mul
#check @MvPolynomial.homogeneousSubmodule_mul
#check @MvPolynomial.homogeneousComponent
#check @MvPolynomial.sum_homogeneousComponent
#check @MvPolynomial.homogeneousComponent_mem
#check @MvPolynomial.homogeneousComponent_of_mem
#check @MvPolynomial.totalDegree
#check @MvPolynomial.totalDegree_mul
#check @MvPolynomial.totalDegree_mul_of_isDomain
#check @Ch7.IsHomogeneousPolynomial
#check @Ch7.IsHomogeneousPolynomial_iff
#check @Ch7.IsHomogeneousPolynomial.isHomogeneous
#check @Ch7.exercise_7_4_7_add
#check @Ch7.exercise_7_4_7_mul
#check @Ch7.exercise_7_4_7_totalDegree_decomposition
#check @Ch7.exercise_7_4_7_top_component_ne_zero
#check @Ch7.exercise_7_4_7_decomposition_unique
#check @Ch7.exercise_7_4_7_totalDegree_mul_le
#check @Ch7.exercise_7_4_7_totalDegree_mul_eq
